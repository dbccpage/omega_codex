import Gln.GaussianModel.AllRanks.MirrorAutomorphism.LangFrameComponents
import Gln.GaussianModel.AllRanks.MirrorAutomorphism.Maps

namespace Grand.Mirror
open GaussianFoundations GaussianFoundations.Galois Maass RankTwoForms.Planes Filter Topology Finset Lin.Sub Function
noncomputable section

variable {τ : Scale} {L : Lin} [World L] {W : AllFields τ L} {p : Nat.Primes} {Q Q' : Width (deepScale τ p)} [Q.Linear] [Q'.Linear] {𝕜 : Residue W p}
  {γ ψ b : ZMod p → ℝ} {v w θ κ : ℝ} {Λ : Type} {m n : ℕ}

def lineMass (o : ZMod p × ZMod p → ℝ) : ℝ := (∑ b, o b) / p

def Follows (γ : ZMod p → ℝ) (b : ZMod p → ZMod p) (o : ZMod p × ZMod p → ℝ) (ψ : ZMod p → ℝ) : Prop :=
  ∀ k j c, 0 < γ c → ψ j ≤ o (j + b k, k + c * (j + b k))

theorem rk_polys_unit (F : 𝕜.ordinary.Frame Q) : rk (F.polys Unit w) = max (min w 1) 0 := by
  simpa [Ordinary.Frame.residueOrderPolys] using F.rk_residueOrderPolys (w := w) le_rfl

theorem dist_polys_le (F : 𝕜.ordinary.Frame Q) (v w) : dist (F.polys Unit v) (F.polys Unit w) ≤ |v - w| := by
  simpa using F.dist_model_le (S := (∅ : Finset Unit)) (s := 0) (by simp) v w 0 0

namespace Product
variable (P : Product 𝕜.ordinary Q' Q) (pos : 0 < Q.scale)

theorem eq_zero_of_space (h : v ≤ 0) {x} (m : x ∈ P.space γ v) : x = 0 := funext fun j => by
  simpa [funext_iff] using P.fibre.polys_mono h (mem_pow.1 m j).2

include pos

theorem exists_jets {o : ZMod p × ZMod p → ℝ} (z : 0 ≤ o) (le : ∀ b, o b ≤ κ) (wide : 2 * p * κ * Q.scale < Q'.scale) :
    ∃ (f : 𝕜.k.Map (ZMod p) (ZMod p × ZMod p)) (J : 𝕜.k.Sub _), On P.sites f.graph ∧ On P.fibre.sites J ∧ (∀ x, f x ∈ J) ∧ rk J ≤ ∑ b, o b ∧
      ∀ γ v, 0 ≤ γ → ∑ c, γ c ≤ 1 → ∀ x ∈ (P.line.polys Unit 2⁻¹).pow _, x ∈ P.kernel γ v o ↔ x ∈ P.space γ v ∧ f x ∈ (P.line.residueOrderPolys 1 γ).pow _ := by
  have k : 0 ≤ κ := (z 0).trans (le 0)
  have pos' : 0 < Q'.scale := lt_of_le_of_lt (by positivity) wide
  have d := Q'.le_len (t := 2⁻¹) (ratio_of_N pos' (Width.ratio_add _ (Width.ratio_const _ p) (Width.ratio_mul _ p
    (Width.ratio_add _ ratio_depth (Q.ratio_N (Q.ratio_len k)))))) (by rw [div_lt_iff₀ pos']; linarith)
  obtain ⟨f, s, r, e⟩ := P.exists_lift (jetSpace Q o) (killed 𝕜) (a := jets Q o) (Q'.ratio_len (t := 2⁻¹) (by simp)) (by norm_num)
    (d.mono fun i d u _ m l => dvd_coeff_jetMatrix id (lt_of_le_of_lt (le_trans (by gcongr; exact u.2.le.trans (Q.len_mono (le _) _)) d) l))
  refine ⟨f, _, s, ?_, r, ?_, fun γ v z l x m => and_congr_right' ?_⟩
  · classical
    rw [Acts.sub_eq]
    exact (P.fibre.hasMap_op _ _ fun _ _ => P.fibre.on_act (Entries.one.part ..)).image (Class.top _)
  · refine Q.ratio_le (P.fibre.ratio_sub _) (n := fun i => ∑ b, Q.len (o b) i)
      (by simpa [Width.Ratio, sum_div] using tendsto_finsetSum univ fun b _ => Q.ratio_len (z b)) (.of_forall fun i => ?_)
    simpa using Fintype.card_le_of_injective (fun r : JetIndex Q o i => (⟨r.1.1, r.1.2, r.2⟩ : Σ b, Fin (Q.len (o b) i)))
      fun _ _ e => Subtype.ext (Prod.ext (congrArg (·.1) e) (Fin.ext (congrArg (·.2.1) e)))
  have e := e _ (fits z l) x (by norm_num at m ⊢; exact m)
  refine Lin.Map.mem_preimage.trans ?_
  simp [funext_iff, e, Ordinary.Frame.mem_residueOrderPolys_one, Unique.forall_iff]

theorem exists_split (z : 0 ≤ γ) (l : ∑ c, γ c ≤ 1) (thin : ∀ c, γ c * Q'.scale < θ * Q.scale) (b : ZMod p → ZMod p) :
    ∃ Φ : 𝕜.k.Map (ZMod p) (ZMod p), On P.sites Φ.graph ∧ (∀ x, Φ x ∈ (P.line.polys Unit (∑ c, γ c)).pow _) ∧ (∀ x ∈ P.space γ (1 - θ), Φ x = 0 → x = 0) ∧
      ∀ o ψ v, ψ ≤ 1 → Follows γ b o ψ → ∀ x ∈ P.kernel γ (min v 1 - θ) o, Φ x ∈ (P.fibre.residueOrderPolys v ψ).pow _ := by
  choose t i s e using fun k => P.fibre.exists_affine pos one_ne_zero (b k)
  refine ⟨.comp (.ofMat (.pull (·, ()))) (.tuple fun k => (t k).comp (.comp (.ofMat (.pull fun _ => k)) (P.split γ))),
    Class.HasMap.comp (.ofMat _) (.tuple fun k => .comp (On.inr (s k)) (.comp (.ofMat _) (P.on_cell ..))), fun x => mem_pow.2 fun k => ?_, fun x m h => ?_,
    fun o ψ v one h x m => ?_⟩
  · simpa using apply_mem_pow (On.indep (s k) P.line.on_polys_unit P.disjoint.symm) (mem_pow.2 fun _ => P.split_mem_line z l x k)
  · obtain c | c := le_total 1 θ
    · exact P.eq_zero_of_space (sub_nonpos.2 c) m
    exact P.split_injective z l pos thin c le_rfl m (funext fun k => congrFun ((map_eq_zero_iff _ (i k).1).1 (funext fun _ => by simpa using congr($h k) :
      t k (fun _ => P.split γ x k) = 0)) ())
  obtain c | c := le_total (min v 1) θ
  · rw [P.eq_zero_of_space (sub_nonpos.2 c) m.1, map_zero]; exact zero_mem _
  refine mem_pow.2 fun k => P.fibre.residueOrderPolys_mono (min_le_left v 1) le_rfl ?_
  simpa using (e k _ _).le (Lin.Map.mem_image.2 ⟨_, P.split_mem z l pos thin c (min_le_right ..) m (k := k) (ψ := fun j => ψ (j - b k)) (fun _ => one _)
    fun j c g => by simpa using h k (j - b k) c g, rfl⟩)

end Product

theorem exists_lang_off (F' : 𝕜.ordinary.Frame Q') (F : 𝕜.ordinary.Frame Q) (pos : 0 < Q.scale) (two : 2 ≤ m) (wide : 2 * p * κ * Q.scale < Q'.scale) (t0 : 0 ≤ θ)
    (v : Λ → ℝ) {o : Λ → ZMod p × ZMod p → ℝ} (z : 0 ≤ o) (le : ∀ l b, o l b ≤ κ) (many : ∀ l, m * lineMass (o l) ≤ n) :
    ∃ R : Λ → 𝕜.k.Sub (Fin n ⊕ Unit), (∀ l, On F'.sitesᶜ ((R l).comap .inl)) ∧
      (∀ l {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding 𝕜.k Ω) (K : Ω.Sub Unit), On F'.sites K →
        min (v l) 1 - θ - m * lineMass (o l) * (1 - rk K) ≤ rk ((j (R l)).relImage (K.pow _))) ∧
      ∀ γ b, 0 ≤ γ → ∑ c, γ c ≤ 1 → (∀ c, γ c * Q'.scale < θ * Q.scale) → ∃ u : 𝕜.k.Map Unit Unit, Bijective u ∧ ∀ l ψ, 0 ≤ ψ → ψ ≤ 1 → Follows γ b (o l) ψ →
        dist (u.image ((R l).relImage ((F'.residueOrderPolys 1 γ).pow _))) (F.residueOrderPolys (v l) ψ) ≤
          θ + 2 * |m * ∑ c, γ c - 1| + max (m * lineMass (o l) * ∑ c, γ c - ∑ j, ψ j) 0 := by
  obtain ⟨F₁, d⟩ := Ordinary.Frame.exists_fresh Q 𝕜.ordinary F'.finite.countable
  let P : Product 𝕜.ordinary Q' Q := ⟨F', F₁, d⟩
  have p1 : (1 : ℝ) ≤ p := mod_cast p.2.one_le
  have m2 : (m : ℝ)⁻¹ ≤ 2⁻¹ := by gcongr; exact_mod_cast two
  obtain ⟨E, oE, rE⟩ := exists_rk_off (k := 𝕜.k) (ι := Unit) (F'.finite.union F₁.finite).countable (t := (p : ℝ)⁻¹) (by simp) (by simpa using inv_le_one_of_one_le₀ p1)
  have oU := F'.on_polys_unit (w := (m : ℝ)⁻¹)
  have rN : rk ((F'.polys Unit (m : ℝ)⁻¹ ⊓ E).pow (Fin m × ZMod p)) = 1 := by
    rw [rk_pow, Indep.rk_inf (by sites), F'.rk_polys (by simp) (by simp; linarith), rE]; simp; field_simp
  obtain ⟨Ψ, oΨ, rΨ⟩ := exists_onto Unit F₁.finite.countable (Y := (F'.polys Unit (m : ℝ)⁻¹ ⊓ E).pow (Fin m × ZMod p)) (by sites)
    (rN.trans_le (by simp))
  have iΨ : Injective Ψ := Ψ.injective_iff.2 (by simpa only [rΨ, rN, Nat.card_unique, Nat.cast_one, add_eq_right, rk_eq_zero] using Ψ.rk_ker_add_range)
  have mΨ x : Ψ x ∈ (F'.polys Unit (m : ℝ)⁻¹ ⊓ E).pow _ := rΨ.le (by simp)
  have mE x a : (fun k => Ψ x (a, k)) ∈ E.pow _ := mem_pow.2 fun _ => (mem_pow.1 (mΨ x) _).2
  choose f J oF oJ mJ rJ e using fun l => P.exists_jets pos (z l) (le l) wide
  have rg l : rk ((J l ⊓ E.pow _).right (Fin m)) ≤ m * lineMass (o l) := by
    rw [rk_right, rk_inf_pow (On.indep_compl (On.inr (oJ l)) oE), rE, Nat.card_fin, lineMass, div_eq_mul_inv]; gcongr; exact rJ l
  choose g og eg using fun l => exists_onto (Fin n) F'.finite.countable (Y := (J l ⊓ E.pow _).right (Fin m))
    (by have : On F₁.sites (J l) := oJ l; sites)
    ((rg l).trans (by simpa using many l))
  refine ⟨fun l => through (F₁.polys Unit (min (v l) 1 - θ)) (((f l).right _).comp Ψ) (g l), fun l => by
    convert Class.HasMap.preimage (og l) (Class.bot _) using 1
    ext; rw [mem_comap_inl, rel_through, map_zero]; simp [eq_comm], (and_iff_left_of_imp fun rank γ b g0 g1 thin => ?_).2 fun l Ω _ j K oK => ?_⟩
  swap
  · have r : (((f l).right _).comp Ψ).range ≤ (g l).range := Lin.Map.image_le_iff.2 fun x _ => Lin.Map.mem_preimage.2 (eg l ▸ mem_right.2 fun a =>
      by simpa only [Lin.Map.comp_apply, Lin.Map.right_apply] using mem_inf.2 ⟨mJ l _, apply_mem_pow (On.indep_compl (oF l) oE) (mE x a)⟩)
    rw [map_through j.toHom]
    refine le_trans ?_ (le_rk_through (by simpa only [Hom.map_image, Lax.map_top] using j.mono r) (by simpa using (On.indep_compl oK (j.on (og l))).symm))
    have : rk (j.onMap (g l)).range = rk (g l).range := by rw [← j.rk_eq (g l).range]; simp [-Emb.rk_eq]
    rw [this, eg, j.rk_eq, rk_polys_unit]
    exact sub_le_sub (by grind) (mul_le_mul_of_nonneg_right (rg l) (sub_nonneg.2 (rk_le_one K)))
  obtain ⟨Φ, oΦ, lΦ, iΦ, mΦ⟩ := P.exists_split pos g0 g1 thin b
  obtain ⟨u, bu, eu⟩ := exists_auto_through (X := Ψ.preimage ((P.space γ (1 - θ)).right _)) (h := (Φ.right _).comp Ψ) iΨ fun x m h =>
    (map_eq_zero_iff _ iΨ).1 (funext fun q => congrFun (iΦ _ (mem_right.1 (Lin.Map.mem_preimage.1 m) q.1) (funext fun k => by simpa using congr($h (q.1, k)))) q.2)
  obtain ⟨t, bt, et⟩ := F₁.exists_turn F rfl pos
  refine ⟨t.comp u, bt.comp bu, fun l ψ ψ0 ψ1 h => ?_⟩
  rw [Lin.Map.image_comp, Ordinary.Frame.residueOrderPolys.eq_1 F, ← et _ _ _ _ fun _ _ => .nat _]
  refine (t.dist_image_le _ (F₁.residueOrderPolys (v l) ψ)).trans ?_
  have oK := F'.on_residueOrderPolys (w := 1) (o := γ)
  have rank := rank l (.id _) _ oK
  rw [F'.rk_residueOrderPolys g0, min_self, max_eq_left (sub_nonneg.2 g1), sub_sub_cancel, SitedFieldEmbedding.id_apply] at rank
  rw [dist_eq_two_mul_excess, u.rk_image_eq _ bu.1, F₁.rk_residueOrderPolys ψ0]
  generalize eV : (through (F₁.polys Unit (min (v l) 1 - θ)) (((f l).right _).comp Ψ) (g l)).relImage ((F'.residueOrderPolys 1 γ).pow _) = V at rank ⊢
  suffices exc (u.image V) (F₁.residueOrderPolys (v l) ψ) ≤ |m * ∑ c, γ c - 1| by have := rk_nonneg V; grind
  let U := (F'.polys Unit (m : ℝ)⁻¹).pow (ZMod p)
  let U' := (F'.polys Unit (∑ c, γ c)).pow (ZMod p)
  let X := U ⊓ (F₁.polys Unit (min (v l) 1 - θ)).pow _ ⊓ (f l).preimage ((F'.residueOrderPolys 1 γ).pow _)
  have oX : On P.sites X := Class.inf _ (Class.inf _ (Class.pow _ (On.inl oU)) (Class.pow _ (On.inr F₁.on_polys_unit)))
    (Class.HasMap.preimage (oF l) (Class.pow _ (On.inl oK)))
  have oY : On P.sites (X ⊓ U' ⊓ Φ.preimage U) :=
    Class.inf _ (Class.inf _ oX (Class.pow _ (On.inl F'.on_polys_unit))) (Class.HasMap.preimage oΦ (Class.pow _ (On.inl oU)))
  have a : V ≤ Ψ.preimage ((X ⊓ E.pow _).right _) := fun x m => by
    rw [← eV, relImage_through, image_pow (On.indep_compl oK (og l)).symm] at m
    exact Lin.Map.mem_preimage.2 (mem_right.2 fun a => ⟨⟨⟨mem_pow.2 fun _ => (mem_pow.1 (mΨ x) _).1, mem_pow.2 fun _ =>
      mem_pow.1 (apply_mem_pow (On.indep_compl F₁.on_polys_unit oΨ).symm (mem_pow.2 fun _ => m.1)) _⟩,
      Lin.Map.mem_preimage.2 (mem_pow.2 fun q => by simpa using mem_pow.1 (Lin.Map.mem_preimage.1 m.2).2 (a, q))⟩, mE x a⟩)
  have c : Ψ.preimage ((X ⊓ U' ⊓ Φ.preimage U ⊓ E.pow _).right _) ≤ u.preimage (F₁.residueOrderPolys (v l) ψ) := fun x m => by
    have m a := (mem_right.1 (Lin.Map.mem_preimage.1 m) a).1
    have k a := (e l γ (min (v l) 1 - θ) g0 g1 _ (mem_pow.2 fun k => F'.polys_mono m2 (mem_pow.1 (m a).1.1.1.1 k))).2
      ⟨mem_pow.2 fun k => ⟨mem_pow.1 (m a).1.2 k, mem_pow.1 (m a).1.1.1.2 k⟩, Lin.Map.mem_preimage.1 (m a).1.1.2⟩
    obtain ⟨y, -, r⟩ := Lin.Map.mem_image.1 (rΨ.ge ((mem_pow (x := Φ.right _ (Ψ x))).2 fun q => by
      simpa using ⟨mem_pow.1 (Lin.Map.mem_preimage.1 (m q.1).2) q.2, mem_pow.1 (apply_mem_pow (On.indep_compl oΦ oE) (mE x q.1)) q.2⟩))
    rw [Lin.Map.mem_preimage, eu x (Lin.Map.mem_preimage.2 (mem_right.2 fun a => mem_pow.2 fun j =>
      (mem_pow.1 (k a).1 j).imp_right (F₁.polys_mono (by simp) ·))) y r.symm]
    exact mem_pow.1 (mem_pow_of_apply (On.indep_compl F₁.on_residueOrderPolys oΨ).symm iΨ (x := y) (mem_pow.2 fun q => by
      simpa [r] using mem_pow.1 (mΦ _ _ _ ψ1 h _ (k q.1)) q.2)) ()
  have d : exc X (X ⊓ U' ⊓ Φ.preimage U) ≤ p * |(m : ℝ)⁻¹ - ∑ c, γ c| := by
    grw [excess_inf_le₂, excess_inf_le₂, excess_self₃, zero_add, ← dist_polys_le F', dist_eq_excess_add_excess, mul_add]
    refine add_le_add ((excess_mono₃ (inf_le_left.trans inf_le_left) le_rfl).trans ?_)
      (((excess_mono₃ (fun x _ => Lin.Map.mem_preimage.2 (lΦ x)) le_rfl).trans (Φ.excess_preimage_le₄ U' U)).trans ?_) <;> simp [U, U', excess_pow_eq_card_mul]
  grw [← Lin.Map.image_le_iff.2 c, u.excess_image_le₄, a, Ψ.excess_preimage_le₄, excess_right₂, excess_inf_pow₃ (On.indep_compl oX oE) (On.indep_compl oY oE), rE, d]
  rw [abs_sub_comm, show (m * ∑ c, γ c - 1 : ℝ) = m * (∑ c, γ c - (m : ℝ)⁻¹) by field_simp, abs_mul]
  exact le_of_eq (by simp; field_simp; simp)

theorem exists_lang (F' : 𝕜.ordinary.Frame Q') (F : 𝕜.ordinary.Frame Q) (pos : 0 < Q.scale) (two : 2 ≤ m) (wide : 2 * p * κ * Q.scale < Q'.scale) (t0 : 0 ≤ θ)
    (v : Λ → ℝ) {o : Λ → ZMod p × ZMod p → ℝ} (z : 0 ≤ o) (le : ∀ l b, o l b ≤ κ) (many : ∀ l, m * lineMass (o l) ≤ n) :
    ∃ R : Λ → 𝕜.k.Sub (Fin n ⊕ Unit),
      (∀ l {Ω : Lin} [Tensor Ω] (j : SitedFieldEmbedding 𝕜.k Ω) (K : Ω.Sub Unit), On F'.sites K →
        min (v l) 1 - θ - m * lineMass (o l) * (1 - rk K) ≤ rk ((j (R l)).relImage (K.pow _))) ∧
      ∀ γ b, 0 ≤ γ → ∑ c, γ c ≤ 1 → (∀ c, γ c * Q'.scale < θ * Q.scale) → ∃ u : 𝕜.k.Map Unit Unit, Bijective u ∧ ∀ l ψ, 0 ≤ ψ → ψ ≤ 1 → Follows γ b (o l) ψ →
        dist (u.image ((R l).relImage ((F'.residueOrderPolys 1 γ).pow _))) (F.residueOrderPolys (v l) ψ) ≤
          θ + 2 * |m * ∑ c, γ c - 1| + max (m * lineMass (o l) * ∑ c, γ c - ∑ j, ψ j) 0 :=
  (exists_lang_off F' F pos two wide t0 v z le many).imp fun _ => And.right

end
end Grand.Mirror
