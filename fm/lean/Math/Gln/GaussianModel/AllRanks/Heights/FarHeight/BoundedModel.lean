import Gln.GaussianModel.AllRanks.Heights.FarHeight.Defs
import Gln.GaussianModel.AllRanks.SmallDirections.NewtonBasis
import Gln.GaussianModel.AllRanks.SmallDirections.Norm

noncomputable section

namespace Grand
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology 𝔸 Far Scalar NumberField Real Polynomial
open GaussianFoundations.Motives (Qbar)
open GaussianFoundations.Integers (constants)

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {n M : ℕ} [HasField n] {ι α : Type} [Finite ι] {c R κ : ℝ}

namespace Height

theorem norm_le_real_addr {Y : ℝ} (p : 0 < Y) (t : Fin n → ℚ) : ‖t‖ / Y ≤ ‖real (addr Y t)‖ :=
  (div_le_iff₀ p).2 <| (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => (div_le_iff₀ p).1 <| by
    simpa [real_apply, addr_apply, abs_of_pos p, ← Rat.norm_cast_real] using PiLp.norm_apply_le (real (addr Y t)) i

theorem exists_int_of_mem {t : Fin n → ℚ} (z : M ≠ 0) (h : ratToFinite t ∈ lattice (Fin n) (M : ℚ)⁻¹) : ∃ u : Fin n → ℤ, (M : ℚ) • t = fun i => (u i : ℚ) := by
  choose u e using fun i => algebraMap_mem_multiples.1 (mem_lattice.1 h i)
  exact ⟨u, funext fun i => by simp [← e, z]⟩

theorem exists_box {S : Set (Fin n → 𝔸)} (c : IsCompact S) : ∃ R ≥ 1, ∃ M ≠ 0, S ⊆ Scalar.box n R M := by
  obtain ⟨M, z, m⟩ := (divisible_ne_zero.and (eventually_subset_lattice (c.image (f := finite) (by fun_prop)))).exists
  obtain ⟨R, r⟩ := c.exists_bound_of_continuousOn (f := real) (by fun_prop)
  exact ⟨max R 1, by simp, M, z, fun u h => ⟨le_max_of_le_left (r u h), m _ ⟨u, h, rfl⟩⟩⟩

variable {Q : Width τ} [Q.Linear] (F : RankTwoForms.Planes.Frame W Q) {T : τ → Qbar[X] → Qbar[X]}

theorem hasSize_preimage_model {S : Finset α} {s ψ} {D : L.Div} (o : IsOper Adm T) (deg : ∀ i p, (T i p).degree ≤ p.degree)
    (inj : Function.Injective (F.oper Unit Unit T)) (d : Set.InjOn s (S : Set α)) (pos : 0 ≤ D) (v : ℝ)
    (h : ∀ t ∈ S, ∀ k j : τ → ℕ, (∀ᶠ i in τ.𝒰, k i ≤ Q.len 1 i) → (∀ᶠ i in τ.𝒰, j i < Q.len (ψ t) i) →
      W.Size D fun i => (taylor (s t) (T i (X ^ k i))).coeff (j i)) :
    HasSize ((F.oper Unit Unit T).preimage (F.model v S s ψ)) (ddeg D * min 1 (∑ t ∈ S, max (ψ t) 0)) 0 := by
  have pos := divisor_degree_nonneg pos
  obtain l | l := le_total 1 (∑ t ∈ S, max (ψ t) 0)
  · rw [Acts.model, ← F.multiples_min_one, F.multiples_eq_bot (.model (by simp) ψ) (min_le_of_right_le l), ← Lin.Map.ker, (Lin.Map.injective_iff _).1 inj]
    exact (HasSize.of_neutral Neutral.bot).mono (by positivity) le_rfl
  have e : F.polys Unit v = (F.oper Unit Unit T).preimage (F.polys Unit v) := by
    rw [show F.polys Unit v = F.polys Unit (max v 0) by simp [Acts.polys, Acts.jet]]
    refine eq_of_le_of_rk_le (fun x m => Lin.Map.mem_preimage.2 (F.oper_mem_of_le o deg (le_max_right ..) m)) ?_
    rw [← Lin.Map.rk_image_eq _ _ inj, Lin.Map.image_preimage]; exact rk_mono inf_le_right
  have k t (m : t ∈ S) : HasSize ((F.oper Unit Unit T).preimage (F.kernel Unit 1 (s t) (ψ t))) (ddeg D * max (ψ t) 0) 0 := by
    have j : IsOper Adm fun i p => taylor (s t) p %ₘ X ^ Q.len (ψ t) i := .jet (.adm _) _
    have f : ((F.jet Unit (s t) (ψ t)).comp (F.oper Unit Unit T)).Mor 0 fun _ => D := by
      refine (F.mor_oper (v := 1) (j.comp o) fun k l u => ?_).congr fun x => ?_
      · simp only [coeff_modByMonic_X_pow]; exact SumClosed.ite (h t m k u l) fun _ => SumClosed.zero
      · rw [Lin.Map.comp_apply, F.mem_polys.1 (by simp [F.polys_eq_top])]; exact (F.oper_oper j o deg x).symm
    rw [Acts.kernel, F.polys_eq_top (by simp), top_inf_eq, ← Lin.Map.preimage_comp]
    have r : rk ((F.jet Unit (s t) (ψ t)).comp (F.oper Unit Unit T)).range ≤ max (ψ t) 0 := by
      refine le_trans (rk_mono ?_) ((F.rk_polys_eq_min (κ := Unit) (le_max_right (ψ t) 0)).trans_le (min_le_left ..))
      rw [Lin.Map.image_le_iff]; intro x _
      rw [Lin.Map.mem_preimage, Lin.Map.comp_apply]
      exact F.polys_mono (le_max_left (ψ t) 0) (F.jet_mem_polys (.adm (s t)) (ψ t) (F.oper Unit Unit T x))
    have := f.ht_ker_add_image Bdl.top
    rw [top_inf_eq, ht_top] at this
    exact .of_height_le₂ (Class.HasMap.preimage (P := Bdl) f.1 Bdl.bot) (by linarith [ht_nonneg (f.bundle_image Bdl.top), mul_le_mul_of_nonneg_left r pos])
  convert (HasSize.finsetInf k).inf_neutral (e ▸ F.neutral_polys) using 1
  · rw [F.model_eq_finsetInf (by simp) fun _ a _ b n => distinct_adm.2 (d.ne a b n)]; ext; simp [and_comm]
  · rw [min_eq_right l, Finset.mul_sum]
  · simp

theorem eventually_len_le {t : ℝ} (l : max t 0 * Q.scale < c) : ∀ᶠ i in τ.𝒰, Q.len t i ≤ c * τ.N i :=
  ((Q.ratio_N (Q.ratio_len (le_max_right t 0))).eventually_le_const l).mono fun i h => (div_le_iff₀ (mod_cast τ.N_pos i)).1 (by simpa using h)

end Height

namespace FarHeight
open Grand.Height
variable (H : FarHeight W n) (w : Pos) (b : ∀ k, H.K k) (l : Cond n) (k : ℕ)

def basisConst (n : ℕ) : ℝ := (SmallDir.exists_basis n).choose

theorem basisConst_pos (n) : 0 < basisConst n := (SmallDir.exists_basis n).choose_spec.1

def basis : Qbar[X] ≃ₗ[Qbar] Qbar[X] := ((SmallDir.exists_basis n).choose_spec.2 (H.dir k) (H.e k)).choose

theorem degree_basis (p) : (H.basis k p).degree = p.degree := ((SmallDir.exists_basis n).choose_spec.2 (H.dir k) (H.e k)).choose_spec.1 p

theorem isOper_basis : IsOper Adm fun _ : τ => H.basis k := (((SmallDir.exists_basis n).choose_spec.2 (H.dir k) (H.e k)).choose_spec.2 τ).1

theorem isOper_basis_symm : IsOper Adm fun _ : τ => (H.basis k).symm := (((SmallDir.exists_basis n).choose_spec.2 (H.dir k) (H.e k)).choose_spec.2 τ).2.1

theorem basis_jets (R : ℝ) (z : M ≠ 0) : ∀ w ≥ 0, ∀ κ ≥ 0, ∃ D ≥ 0, ddeg D ≤ basisConst n * (H.excess k + log⁺ R + log M) * (w + κ * H.side k ^ n) ∧
    ∀ s : H.K k, M * s ∈ (H.dir k).members → house s ≤ R → ∀ m j : τ → ℕ, (∀ᶠ i in τ.𝒰, m i ≤ w * τ.N i) → (∀ᶠ i in τ.𝒰, j i ≤ κ * τ.N i) →
      W.Size D fun i => (taylor (H.e k s) (H.basis k (X ^ m i))).coeff (j i) :=
  (((SmallDir.exists_basis n).choose_spec.2 (H.dir k) (H.e k)).choose_spec.2 τ).2.2 W R M z

abbrev frame := (levels W).frame (w * density (H.pt k).g)

def change : Auto L := Auto.ofMap ((H.frame w k).oper Unit Unit fun _ => H.basis k) <| by
  have i : Function.Injective ((H.frame w k).oper Unit Unit fun _ => H.basis k) := Function.LeftInverse.injective fun x =>
    ((H.frame w k).oper_oper (H.isOper_basis_symm k) (H.isOper_basis k) (by simp [degree_basis]) x).trans (by simp)
  exact ⟨i, (Lin.Map.injective_iff_surjective _ rfl).1 i⟩

def monomial : L.Sub Unit := (H.frame w k).model (l.2 / w) (vectors (H.pt k).g l.1) (fun t => H.e k (b k + (H.dir k).site t))
  fun t => l.1 (address (H.pt k).g t) / (w * density (H.pt k).g)

def term : L.Sub Unit := (H.change w k).1.preimage (H.monomial w b l k)

theorem monomial_zero : H.monomial w 0 l k = (H.pt k).model W w l := by simp [monomial, ← site_eq]; rfl

theorem alike_term : Alike (H.term w 0 · k) ((H.pt k).model W w) := by
  simpa only [term, monomial_zero, Lin.Map.image, Lin.Map.preimage, Auto.graph_inv, Lin.Sub.relImage_relSymm] using
    Alike.image (Auto.bijective (H.change w k)⁻¹) ((H.pt k).model W w)

variable {H b l} in
theorem IsOffset.hasSize_term (o : H.IsOffset b c) (r : 1 ≤ R) (z : M ≠ 0) (s : Function.support l.1 ⊆ Scalar.box n R M) (p : 0 < κ) (le : ∀ u, l.1 u ≤ κ) :
    ∀ᶠ k in H.𝒰, HasSize (H.term w b l k) (2 * basisConst n * (c + 3 + log R + log M) * (w + κ) * min 1 (Far.degree (H.pt k).g l.1 / w) * H.unit k) 0 := by
  filter_upwards [o.out, H.tendsto.eventually (eventually_injOn W l.1.hasCompactSupport)] with k ⟨m, h⟩ inj
  have w0 := w.2
  have d0 := density_pos (H.pt k).g
  have T1 := H.one_le_excess k
  have c0 := o.1
  have R0 := log_nonneg r
  have sc := (levels W).scale_width (mul_pos w0 d0)
  obtain ⟨D, pos, deg, jets⟩ := H.basis_jets k (exp ((c + 2 + log R) * H.excess k)) z (2 * (w * density (H.pt k).g)) (by positivity) (2 * κ) (by positivity)
  refine (hasSize_preimage_model (H.frame w k) (H.isOper_basis k) (by simp [degree_basis]) (Auto.bijective (H.change w k)).1
    (fun t a u a' e => inj (subset_tsupport _ (mem_vectors.1 a)) (subset_tsupport _ (mem_vectors.1 a')) (by simpa [site_eq] using e)) pos _
    fun t a i j li lj => ?_).mono ?_ le_rfl
  · have ⟨near, int⟩ := s (mem_vectors.1 a)
    rw [address_eq] at near int
    obtain ⟨u, e⟩ := exists_int_of_mem z int
    refine jets _ ?_ ?_ i j ?_ ?_
    · have := add_mem (nsmul_mem m M) ((H.dir k).site_mem u)
      rw [← e, map_smul] at this; simpa [mul_add, Rat.smul_def] using this
    · grw [house_add_le, h, (H.dir k).house_le, norm_le_real_addr (H.side_pos k), near]
      calc _ = exp (c * H.excess k) + exp (H.excess k + log R) := by rw [exp_add, exp_log (by linarith)]
        _ ≤ exp ((c + 1 + log R) * H.excess k) * (1 + 1) := by rw [mul_add, mul_one]; gcongr exp ?_ + exp ?_ <;> nlinarith
        _ ≤ _ := by grw [add_one_le_exp 1, ← exp_add]; gcongr 1; linarith
    · filter_upwards [li, eventually_len_le (t := 1) (c := 2 * (w * density (H.pt k).g)) (by rw [sc]; simp; nlinarith)] with i a b using le_trans (mod_cast a) b
    · filter_upwards [lj, eventually_len_le (t := l.1 (address (H.pt k).g t) / (w * density (H.pt k).g)) (c := 2 * κ) (by
        rw [sc, max_mul_of_nonneg _ _ (by positivity), div_mul_cancel₀ _ (by positivity)]; grind)] with i a b using le_trans (mod_cast a.le) b
  have e : ∑ t ∈ vectors (H.pt k).g l.1, max (l.1 (address (H.pt k).g t) / (w * density (H.pt k).g)) 0 = Far.degree (H.pt k).g l.1 / w := by
    simp only [Far.degree, div_div, Finset.sum_div, mul_comm _ w.1, ← max_div_div_right (mul_pos w0 d0).le, zero_div]
  rw [mul_right_comm _ (min ..), ← e]
  refine mul_le_mul_of_nonneg_right (deg.trans ?_) (by positivity)
  have := basisConst_pos n
  rw [posLog_apply, log_exp, max_eq_right (by positivity), unit, ← density_eq]
  calc _ ≤ basisConst n * (H.excess k + (c + 2 + log R) * H.excess k + log M * H.excess k) * (2 * (w * density (H.pt k).g) + 2 * κ * density (H.pt k).g) := by
        gcongr; exact le_mul_of_one_le_right (log_natCast_nonneg M) T1
    _ = _ := by ring

def kernel : H.world.Sub Unit := H.limit.lim (H.term w b l)

variable {H b} in
theorem IsOffset.to_kernel (o : H.IsOffset b c) : H.limit.To (H.term w b l) (H.kernel w b l) := by
  obtain ⟨R, r, M, z, s⟩ := exists_box l.1.hasCompactSupport
  obtain ⟨κ, p, le⟩ := (l.1.hasCompactSupport.isCompact_range l.1.continuous).isBounded.exists_pos_norm_le
  refine H.limit.to_lim <| .of_ht_le (C := 2 * basisConst n * (c + 3 + log R + log M) * (w + κ) * 1) <|
    (o.hasSize_term w r z ((subset_tsupport _).trans s) p fun u => le_of_abs_le (le _ ⟨u, rfl⟩)).mono fun k h => (hasSize_zero.1 h).imp_right fun h => ?_
  have := basisConst_pos n; have := w.2; have := o.1; have := log_nonneg r; have := H.unit_pos k
  exact (div_le_iff₀ this).2 (h.trans (by gcongr; simp))

variable {H b l} in
theorem IsOffset.hasSize_kernel (o : H.IsOffset b c) (r : 1 ≤ R) (z : M ≠ 0) (s : Function.support l.1 ⊆ Scalar.box n R M) (p : 0 < κ) (le : ∀ u, l.1 u ≤ κ) :
    HasSize (H.kernel w b l) (2 * basisConst n * (c + 3 + log R + log M) * (w + κ) * min 1 ((∫ u, max (l.1 u) 0) / w)) 0 :=
  hasSize_zero.2 <| (o.to_kernel w l).ht_le_of_tendsto
    ((o.hasSize_term w r z s p le).mono fun k h => (hasSize_zero.1 h).imp_right (div_le_iff₀ (H.unit_pos k)).2)
    ((tendsto_const_nhds.min (((tendsto_degree l.1).comp ((tendsto_lattice W).comp H.tendsto)).div_const _)).const_mul _)

def model : FarModel H.world n := fun w => H.kernel w 0

theorem to_model : H.limit.To (H.term w 0 l) (H.model w l) := IsOffset.zero.to_kernel w l

theorem incl_model : H.incl (H.model w l) = ulim H.𝒰 (H.term w 0 l) := H.limit.to_iff.1 (H.to_model w l)

theorem isGeneric : IsGeneric W H.coeff H.model := fun t => by
  rw [← t.value_map _ _ H.incl, incl_comp_coeff, GenericPoint.const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]
  simp only [incl_model]
  exact isGeneric_ultralimit (T := fun k w l => H.term w 0 l k)
    (fun t => ((tendsto_count W t).comp H.tendsto).congr fun k => SameCounts.of_alike _ (H.alike_term · k) t) t

def emb : SitedFieldEmbedding (Sht W n) H.world := H.isGeneric.emb

@[simp] theorem emb_const (C : (Const L).Sub ι) : H.emb (Sht.const W n C) = H.coeff C := H.isGeneric.emb_const C

variable {H} {Y : ℕ → L.Sub ι} {Z : H.world.Sub ι} {A : (Sht W n).Sub ι}

theorem tendsto_gap (h : H.limit.To Y Z) (e : FarFormula L n ι) :
    Tendsto (fun k => e.gap (constants L).incl ((H.pt k).model W) (Y k)) H.𝒰 (𝓝 (e.gap H.coeff H.model Z)) := by
  rw [← e.gap_emb _ _ _ H.incl, incl_comp_coeff, GenericPoint.const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp, H.limit.to_iff.1 h]
  simp only [incl_model]
  exact (e.tendsto_gap H.𝒰 _ (fun k w l => H.term w 0 l k) Y).congr fun k => e.gap_eq_of_alike _ (H.alike_term · k) _

variable (H A) in
@[simp] theorem incl_emb : H.incl (H.emb A) = H.toGenericPoint.emb A := by
  obtain ⟨Y, h⟩ := H.limit.exists_to (H.emb A)
  refine (IsGeneric.emb_eq_of_le _ fun e => le_of_eq ?_).symm
  rw [← H.isGeneric.gap_emb, H.limit.to_iff.1 h, GenericPoint.const, ← SitedFieldEmbedding.ulim_const_eq_udiag_comp]
  exact tendsto_nhds_unique (e.tendsto_gap H.𝒰 _ _ Y) (tendsto_gap h e)

theorem to_emb_iff : H.limit.To Y (H.emb A) ↔ H.toGenericPoint.emb A = ulim H.𝒰 Y := by rw [H.limit.to_iff, ← incl_emb]

variable (H) in
@[reducible] def height : Maass.Height (Sht.consts W n) ⊤ where
  L := H.world
  emb := H.emb.toPartialFieldEmb ⊤
  le := le_top
  neutral := by rintro _ _ _ ⟨C, -, rfl⟩; exact show Neutral (H.emb _) from H.emb_const C ▸ H.neutral_coeff C

variable (H A) in
theorem height_emb : H.height.emb A = H.emb A := rfl

end FarHeight
end Grand
