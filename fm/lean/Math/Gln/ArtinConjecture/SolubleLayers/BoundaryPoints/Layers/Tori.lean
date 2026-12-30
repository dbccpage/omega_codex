import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Tori
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Enlargement
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Layers.RegularElements
import Gln.ArtinConjecture.SolubleLayers.BoundaryPoints.Local.CriticalPoint
namespace ArtinSoluble.D.TorAux
open Lines Filter
open PadicHodge (Qp)
variable {p : ℕ} [hp : Fact p.Prime] {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {S T Q : Set (Place p)} {l : L.G → ℤ_[p]}
  {w : Place p}

theorem fg_homs {K : LimitField p} (hS : IsPrimeSet K S) : (Homs K S).FG := by
  obtain ⟨s, hs⟩ := Cl.fg hS
  choose r hr using toCl_surjective K.toSubgroup S
  refine Module.Finite.iff_fg.1 (.of_injective (LinearMap.funLeft ℤ_[p] ℤ_[p] (fun x : s => r x) ∘ₗ (Homs K S).subtype)
    ((injective_iff_map_eq_zero _).2 fun l h => Subtype.ext (funext fun g => ?_)))
  obtain ⟨F, hF⟩ := Aux.exists_cl (K := K) (S := S) ⟨.mk' (fun g => .ofAdd (l.1 g)) l.2.1, l.2.2.1⟩ l.2.2.2
  replace hF : ∀ g, F (toCl _ S g) = .ofAdd (l.1 g) := fun g => Eq.trans (by simp) (hF g g.2)
  have := hs.ge.trans (Subgroup.topologicalClosure_minimal (t := F.toMonoidHom.ker) _ ((Subgroup.closure_le _).2 fun x hx =>
    show F x = 1 by rw [← hr x, hF]; exact congrFun h ⟨x, hx⟩) (isClosed_eq (X := ℤ_[p]) (continuous_toAdd.comp F.continuous) continuous_const))
  exact (hF g).symm.trans (this trivial)

theorem g₀_mem (L : D.TotallyRealLayer) : D.g₀ ∈ L.F := D.Ω_le _ L.reach D.g₀_mem

theorem conj_mem {γ x : 𝔾 p} (hγ : γ ∈ L.F) (hx : x ∈ L.K) : γ * x * γ⁻¹ ∈ L.K :=
  ⟨D.conj_mem_K ((LayerAuxiliary.pow_mem L).1 hγ) hx.1, L.F.mul_mem (L.F.mul_mem hγ hx.2) (L.F.inv_mem hγ)⟩

theorem coord_mono (h : L.IsCoord S l) (k : S ⊆ T) : L.IsCoord T l := { h with hom := Homs.mono k h.hom }

variable (c : IsConj L.K D.g₀)

theorem isCoord (h : l ∈ Homs L.K S) (a : c.Anti l) (inv : ∀ γ ∈ L.F, ∀ w ∈ D.E.P, γ • w ∈ D.E.P → ∀ g g' : L.G,
    ↑g ∈ w.D → ↑g' ∈ (γ • w).D → (g' : 𝔾 p) = γ * g * γ⁻¹ → l g' = l g) : L.IsCoord S l := by
  replace inv := fun γ hγ w hw hw' (g g' : L.G) hg e => inv γ hγ w hw hw' g g' hg (by rw [e]; exact Place.conj_mem_D_smul.2 hg) e
  refine ⟨h, fun g g' e => (congrArg l (Subtype.ext e)).trans (a g), fun γ hγ w hw g g' hg e => ?_⟩
  by_cases m : w ∈ D.E.P
  · exact inv γ hγ.1 w m ((D.E.isPrimeSet_P le_rfl).stable γ hγ.2 w m) g g' hg e
  have nE := Local.g₀_notMem_E D
  rw [← neg_inj, ← a, ← a]
  refine inv (D.g₀ * γ * D.g₀⁻¹) (mul_mem (mul_mem (g₀_mem L) hγ.1) (inv_mem (g₀_mem L))) (D.g₀ • w)
    ((D.E.smul_mem_P nE).2 ⟨hw, m⟩) ?_ _ _ (Place.conj_mem_D_smul.2 hg) (by simp [e, mul_assoc])
  rw [mul_smul, inv_smul_smul, mul_smul, D.E.smul_mem_P nE]
  exact (D.E.isPrimeSet_conjugatePlaces le_rfl).stable γ hγ.2 w ⟨hw, m⟩

theorem isCoord_tame (h : l ∈ Tame L.K S) (a : c.Anti l) : L.IsCoord S l :=
  isCoord c h.1 a fun _ _ _ m m' g g' k k' _ => by rw [h.2 _ (D.E.P_subset m) g k, h.2 _ (D.E.P_subset m') g' k']

include c in
theorem exists_coord {P} (h : AuxSet L.K D.g₀ P T Q) (hw : w ∈ D.E.P) (f : ↥(w.D ⊓ L.K) →ₜ* Multiplicative ℤ_[p]) :
    ∃ l, L.IsCoord (Q ∪ pPlaces p) l ∧ ∀ g : L.G, (∀ h : ↑g ∈ w.D, l g = (f ⟨g, h, g.2⟩).toAdd) ∧
      ∀ v ∈ D.E.P \ w.prime L.F, ↑g ∈ v.D → l g = 0 := by
  have mem : ∀ {γ x : 𝔾 p} {u : Place p}, γ ∈ L.F → γ • u = w → x ∈ u.D ⊓ L.K → γ * x * γ⁻¹ ∈ w.D ⊓ L.K :=
    fun hγ e hx => ⟨by rw [← e]; exact Place.conj_mem_D_smul.2 hx.1, conj_mem hγ hx.2⟩
  have : ∀ u : Place p, ∃ F : ↥(u.D ⊓ L.K) →ₜ* Multiplicative ℤ_[p], ((∀ γ ∈ L.F, γ • u ≠ w) → F = 1) ∧
      ∀ γ ∈ L.F, γ • u = w → ∀ x y, y.1 = γ * x.1 * γ⁻¹ → F x = f y := fun u => by
    by_cases! ex : ∀ γ ∈ L.F, γ • u ≠ w
    · exact ⟨1, fun _ => rfl, fun γ hγ e => (ex γ hγ e).elim⟩
    obtain ⟨δ, hδ, eδ⟩ := ex
    let j : ↥(u.D ⊓ L.K) →ₜ* ↥(w.D ⊓ L.K) := ⟨.mk' (fun x => ⟨_, mem hδ eδ x.2⟩) fun _ _ => Subtype.ext (by simp),
      Continuous.subtype_mk (f := fun x : ↥(u.D ⊓ L.K) => δ * x.1 * δ⁻¹) (by fun_prop) _⟩
    refine ⟨f.comp j, fun n => (n δ hδ eδ).elim, fun γ hγ e x y ey => ?_⟩
    have dD : γ * δ⁻¹ ∈ w.D := Place.mem_D.2 (by rw [mul_smul, inv_smul_eq_iff.2 eδ.symm, e])
    have dF := mul_mem hγ (inv_mem hδ)
    obtain ⟨d, ed⟩ : ∃ d : ↥(w.D ⊓ L.K), d.1 = γ * δ⁻¹ :=
      ⟨⟨_, dD, D.K1_le_K (D.K1_split w (D.E.P_subset hw) ⟨dD, (LayerAuxiliary.pow_mem L).1 dF⟩), dF⟩, rfl⟩
    rw [show y = d * j x * d⁻¹ from Subtype.ext (by change _ = d.1 * (δ * x.1 * δ⁻¹) * d.1⁻¹; rw [ey, ed]; group)]
    simp
  choose F F0 F1 using this
  have hE : L.K ≤ D.E.E := L.le.trans D.K_le_E
  obtain ⟨n, v, hv⟩ := IsPrimeSet.exists_reps (K := L.K) (D.E.isPrimeSet_P hE)
  obtain ⟨l, hl, an, -, val⟩ := h.exists_anti_P c hE (Local.g₀_notMem_E D) hv fun i => F (v i)
  have key : ∀ u ∈ D.E.P, ∀ g : L.G, ↑g ∈ u.D → ((∀ γ ∈ L.F, γ • u ≠ w) → l g = 0) ∧
      ∀ γ ∈ L.F, γ • u = w → ∀ y, y.1 = γ * g.1 * γ⁻¹ → l g = (f y).toAdd := fun u hu g hg => by
    obtain ⟨i, k, hk, rfl⟩ := hv.surj u hu
    lift k to L.G using hk
    rw [← Homs.conj hl k⁻¹, inv_inv, val i (k⁻¹ * g * k) (Place.mem_D_smul.1 hg)]
    refine ⟨fun no => ?_, fun γ hγ e y ey => congrArg _ (F1 _ (γ * k) (mul_mem hγ k.2.2) (by rwa [mul_smul]) _ _ (by simp [ey, mul_assoc]))⟩
    rw [F0 _ fun γ hγ e => no (γ * k.1⁻¹) (mul_mem hγ k⁻¹.2.2) (by rwa [mul_smul, inv_smul_smul])]; rfl
  refine ⟨l, isCoord c hl an fun γ hγ u hu hu' g g' hg hg' e => ?_, fun g =>
    ⟨fun hg => (key w hw g hg).2 1 (one_mem _) (one_smul _ _) _ (by simp),
      fun u hu hg => (key u hu.1 g hg).1 fun γ hγ e => hu.2 ⟨γ⁻¹, inv_mem hγ, inv_smul_eq_iff.2 e.symm⟩⟩⟩
  by_cases! ex : ∀ δ ∈ L.F, δ • u ≠ w
  · rw [(key u hu g hg).1 ex, (key _ hu' g' hg').1 fun δ hδ => by rw [← mul_smul]; exact ex _ (mul_mem hδ hγ)]
  obtain ⟨δ, hδ, eδ⟩ := ex
  rw [(key u hu g hg).2 δ hδ eδ ⟨_, mem hδ eδ ⟨hg, g.2⟩⟩ rfl]
  exact (key _ hu' g' hg').2 (δ * γ⁻¹) (mul_mem hδ (inv_mem hγ)) (by rwa [mul_smul, inv_smul_smul]) _ (by simp [e, mul_assoc])

theorem exists_integral {G : Type} [Group G] [TopologicalSpace G] [CompactSpace G] (f : G →ₜ* Multiplicative ℚ_[p]) :
    ∃ (a : ℚ_[p]) (f₀ : G →ₜ* Multiplicative ℤ_[p]), ∀ g, a * ((f₀ g).toAdd : ℤ_[p]) = (f g).toAdd := by
  have cf : Continuous fun g => (f g).toAdd := continuous_toAdd.comp f.continuous
  obtain ⟨r, hr⟩ := isCompact_univ.exists_bound_of_continuousOn cf.continuousOn
  obtain ⟨a, ha⟩ := NormedField.exists_lt_norm ℚ_[p] r
  have pos : 0 < ‖a‖ := (norm_nonneg _).trans_lt ((hr 1 trivial).trans_lt ha)
  have le : ∀ g, ‖(f g).toAdd / a‖ ≤ 1 := fun g => by rw [norm_div, div_le_one pos]; exact (hr g trivial).trans ha.le
  obtain ⟨m, cm, hm⟩ : ∃ m : G → ℤ_[p], Continuous m ∧ ∀ g, (m g : ℚ_[p]) = (f g).toAdd / a :=
    ⟨fun g => ⟨_, le g⟩, (cf.div_const a).subtype_mk le, fun _ => rfl⟩
  have add : ∀ x y, m (x * y) = m x + m y := fun x y => PadicInt.ext (by simp [hm, add_div])
  exact ⟨a, ⟨.mk' (fun g => .ofAdd (m g)) add, continuous_ofAdd.comp cm⟩,
    fun g => (congrArg (a * ·) (hm g)).trans (mul_div_cancel₀ _ (norm_pos_iff.1 pos))⟩

theorem twist_apply (𝒯 : Torus Y L) (ξ g) : 𝒯.twist ξ g = L.half zq g * ξ (𝒯.π g) := MonoidHom.mul_apply _ _ _

theorem exists_append (𝒯 : Torus Y L) (s : Finset (L.G → ℤ_[p])) (h : ∀ l ∈ s, L.IsCoord 𝒯.S l) :
    ∃ 𝒯' : Torus Y L, 𝒯'.S = 𝒯.S ∧ 𝒯'.σ = 𝒯.σ ∧ (∀ l ∈ s, ∃ i, 𝒯'.l i = l) ∧ ∀ ξ, ∃ ξ', 𝒯'.twist ξ' = 𝒯.twist ξ := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨𝒯, rfl, rfl, by simp, fun ξ => ⟨ξ, rfl⟩⟩
  | cons l s _ ih =>
    simp only [Finset.forall_mem_cons] at h ⊢
    obtain ⟨𝒰, eS, eσ, mem, tw⟩ := ih h.2
    have old := Fin.snoc_castSucc (α := fun _ => L.G → ℤ_[p]) l 𝒰.l
    refine ⟨𝒰.snoc (l := l) (eS ▸ h.1), eS, eσ, ⟨⟨.last _, Fin.snoc_last (α := fun _ => L.G → ℤ_[p]) l 𝒰.l⟩,
      fun m hm => (mem m hm).elim fun i e => ⟨i.castSucc, (old i).trans e⟩⟩, fun ξ => ?_⟩
    obtain ⟨ξ', e⟩ := tw ξ
    refine ⟨ξ'.comp (Torus.first 𝒰.k.le_succ), MonoidHom.ext fun g => (twist_apply _ _ _).trans ?_⟩
    rw [← e, twist_apply, mul_right_inj]
    exact congrArg (fun x => ξ' (.ofAdd x)) (funext fun i => congrFun (old i) g)

include c in
theorem exists_spans (𝒯 : Torus Y L) {P} (h : AuxSet L.K D.g₀ P T Q) (hQ : Q ⊆ 𝒯.S) :
    ∃ 𝒯' : Torus Y L, 𝒯'.S = 𝒯.S ∧ 𝒯'.σ = 𝒯.σ ∧ 𝒯'.Spans ∧ ∀ ξ, ∃ ξ', 𝒯'.twist ξ' = 𝒯.twist ξ := by
  obtain ⟨s, sub, es⟩ := (Submodule.fg_span_iff_fg_span_finset_subset {l | L.IsCoord 𝒯.S l}).1
    ((fg_homs 𝒯.modulus.level.1).of_le (Submodule.span_le.2 fun _ h => h.hom))
  obtain ⟨𝒯', eS, eσ, mem, tw⟩ := exists_append 𝒯 s sub
  refine ⟨𝒯', eS, eσ, fun w hw f => ?_, tw⟩
  have : CompactSpace ↥(w.D ⊓ L.K) := isCompact_iff_compactSpace.1 (w.isClosed_D.inter L.K.isClosed).isCompact
  obtain ⟨a, f₀, ef⟩ := exists_integral f
  obtain ⟨l, hl, val⟩ := exists_coord c h hw f₀
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ_[p]).1 (Submodule.span_mono (t := .range 𝒯'.l) mem
    (es.le (Submodule.subset_span (coord_mono hl (Set.union_subset hQ 𝒯.modulus.level.2)))))
  refine ⟨fun i => a * b i, fun g => ?_⟩
  rw [show ∑ i, a * b i * 𝒯'.l i g = a * l g by simp [← hb, PadicInt.coe_sum, Finset.mul_sum, mul_assoc]]
  exact ⟨fun k => by rw [(val g).1 k, ef], fun v m k => by simp [(val g).2 v m k]⟩

variable (L) in
theorem exists_log : ∃ m ∈ Homs L.K (pPlaces p), ∀ g : L.G, (m g : ℚ_[p]) = P.padicLogarithm ((eps p g : ℤ_[p]) : ℚ_[p]) := by
  have n1 : ∀ u : ℤ_[p]ˣ, ‖zq u.1‖ = 1 := by simp
  have up : ∀ u : ℤ_[p]ˣ, P.padicLogarithm (zq u.1) = algebraMap ℚ_[p] _ (P.padicLogarithm (u.1 : ℚ_[p])) := fun u => by
    rw [show zq u.1 = algebraMap ℚ_[p] _ (u.1 : ℚ_[p]) from rfl, P.padicLog_algebraMap]; simp
  have le : ∀ g : L.G, ‖P.padicLogarithm ((eps p g : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := fun g => by
    have : (p : ℤ_[p]) ∣ eps p g - 1 := by
      rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod]; simp [D.eps_K g g.2.1]
    obtain ⟨x, hx⟩ := dvd_sub_pow_of_dvd_sub this 1
    have pos := P.Log.norm_p_pos (p := p)
    have lt : ‖zq (eps p g : ℤ_[p]) ^ p - 1‖ < ‖(p : Qp p)‖ := by
      rw [show zq (eps p g : ℤ_[p]) ^ p - 1 = p ^ 2 * zq x by simpa using congrArg zq hx, norm_mul, norm_pow, norm_padicIntEmbedding₅]
      exact (mul_le_of_le_one_right (by positivity) x.2).trans_lt (pow_lt_self_of_lt_one₀ pos P.Log.norm_p_lt one_lt_two)
    rw [← P.norm_padicLogarithm lt, P.plog_pow (n1 _), norm_mul, mul_lt_iff_lt_one_right pos, up, norm_algebraMap'] at lt
    exact lt.le
  obtain ⟨m, hm⟩ : ∃ m : L.G → ℤ_[p], ∀ g : L.G, (m g : ℚ_[p]) = P.padicLogarithm ((eps p g : ℤ_[p]) : ℚ_[p]) := ⟨fun g => ⟨_, le g⟩, fun _ => rfl⟩
  have e : ∀ g, zq (m g) = P.padicLogarithm (zq (eps p g : ℤ_[p])) := fun g => by rw [up, ← hm]; rfl
  have iso : Isometry (zq (p := p)) := AddMonoidHomClass.isometry_of_norm _ norm_padicIntEmbedding₅
  refine ⟨m, ⟨fun a b => iso.injective (by simp [e, P.padicLogarithm_mul₂]), iso.comp_continuous_iff.1 ?_,
    fun w hw g hg => iso.injective (by simp [e, Place.eps_eq_one_of_mem_I hw hg])⟩, hm⟩
  simp only [Function.comp_def, e]
  exact continuous_iff_continuousAt.2 fun g => (P.continuousAt_padicLogarithm (n1 _)).comp (f := fun g : L.G => zq (eps p g : ℤ_[p]))
    (iso.continuous.comp (Units.continuous_val.comp ((eps p).continuous.comp continuous_subtype_val))).continuousAt

include c in
theorem exists_aux (m : L.IsModulus S) {P} (hP : Thick L.K P) : ∃ Q, AuxSet L.K D.g₀ P S Q ∧ L.IsModulus (S ∪ Q) := by
  have b := Thick.hom (K := L.K) (D.toΓ.toMonoidHom.comp (Subgroup.inclusion L.le))
    (D.toΓ.continuous.comp (continuous_inclusion L.le)) (isLevel_pPlaces _).1 (fun x ⟨w, u, v⟩ => toTor_inertia u v)
    (σ := c.φ) (by simp [D.eps_g₀]) D.g₀_good.2
  obtain ⟨Q, h⟩ := exists_auxSet D.p_ne_two (D.K_complex.mono L.le) c (hP.and b) m.level.1
  choose φ hφ using Place.exists_isFrob L.K
  exact ⟨Q, h.anti subset_rfl fun _ => And.left, m.level.union h.primeSet, fun _ k => .inl (m.R_subset k),
    fun w k => k.1.elim (fun s => m.good w ⟨s, k.2⟩)
      fun s => ⟨⟨k.2, _, (hφ w).mem_D, (hφ w).1.1, (h.frob w s ⟨φ w, (hφ w).1⟩ (hφ w)).2⟩, h.deep w s⟩,
    fun w k => k.imp (m.conj w) (h.conj w).2, fun w k => k.elim (m.split w) fun s _ x => (h.degree w s x.1).1⟩

include c in
theorem exists_modulus : ∃ S, L.IsModulus S ∧ ∃ w ∈ S, w ∉ D.pR := by
  have m := D.isGoodModulus_basePlaces
  obtain ⟨q, le, std, new, good⟩ := ((frequently_split c.sq (by simp [D.eps_g₀])).and_eventually (near_std.and
    (((fresh_notMem m.finite).filter_mono near_le_fresh).and (near_φ.eventually (countableNhds_le_nhds _ (D.isOpen_goodElt.mem_nhds D.g₀_good)))))).exists
  have hF := (LayerAuxiliary.pow_mem L).1
  have Z := Place.isPrimeSet_prime (K := L.F.toSubgroup) (w := q.w)
  have deep := std.1.deep
  refine ⟨D.pR ∪ q.w.prime L.F, ⟨(m.toIsLevel.mono L.le).union (Z.mono fun _ h => h.2), fun _ h => .inl (.inr h), ?_,
    fun w h => h.imp (Or.imp (by simp) (D.R_primeSet.stable _ (hF (g₀_mem L)) w)) (Z.stable _ (g₀_mem L) w), ?_⟩,
    q.w, .inr ⟨1, one_mem _, one_smul _ _⟩, by simpa using new 1⟩
  · rintro w ⟨h | ⟨γ, hγ, rfl⟩, n⟩
    · exact ⟨m.good w h n, (m.deep w h n).mono L.le⟩
    refine ⟨(D.good_smul (hF hγ)).2 ⟨deep.1.not_mem_pPlaces, _, std.isFrob.mem_D, good⟩, by simpa using deep.1, fun x hx => ?_⟩
    have h := Place.mem_D_smul.1 hx.1
    simpa using deep.2 ⟨h, le h⟩
  · rintro w ((h | h) | ⟨γ, hγ, rfl⟩) x hx
    · exact D.K1_le_K (D.K1_split w h hx)
    · exact D.R_split w h hx
    · simpa [mul_assoc] using (conj_mem hγ (le (Place.mem_D_smul.1 hx.1))).1

theorem exists_star (m : L.IsModulus S) {P} (h : AuxSet L.K D.g₀ P S Q) :
    (∃ l ∈ Tame L.K (Q ∪ S \ pPlaces p), c.Anti l ∧ ∀ w ∈ S \ pPlaces p, ∃ σ : L.G, ↑σ ∈ w.I ∧ l σ = 1) ∧
      ∃ l ∈ Tame L.K Q, c.Anti l ∧ ∀ w ∈ S \ pPlaces p, ∃ φ : L.G, ↑φ ∈ w.D ∧ l φ = 1 := by
  refine h.exists_star c ⟨fun g hg w k => ⟨m.level.stable g hg w k.1, by simpa using k.2⟩,
    m.level.finite.subset (Set.image_mono fun _ h => h.1)⟩ (fun _ h => h.1) (fun w k => ⟨m.conj w k.1, by simpa using k.2⟩)
    (fun w k => (m.good w k).2) fun w k ⟨g, hg, e⟩ => (LayerAuxiliary.isConj D).not_mem ?_
  have : g⁻¹ * D.g₀ ∈ D.K := m.split w k.1 ⟨Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul]),
    (LayerAuxiliary.pow_mem L).1 (mul_mem (inv_mem hg.2) (g₀_mem L))⟩
  simpa using mul_mem (show g ∈ D.K from hg.1) this

include c in
theorem exists_ell {P} (a : AuxSet L.K D.g₀ P T Q) : ∃ l, L.IsCoord (Q ∪ pPlaces p) l ∧
    ∀ w ∈ D.E.P, ∀ g : L.G, ↑g ∈ w.D → (l g : ℚ_[p]) = ArtinSoluble.P.padicLogarithm ((eps p g : ℤ_[p]) : ℚ_[p]) := by
  obtain ⟨lg, hlg, elg⟩ := exists_log L
  obtain ⟨l, hl, al, el⟩ := a.exists_ell c (E := D.E) (L.le.trans D.K_le_E) (Local.g₀_notMem_E D) hlg
  refine ⟨l, isCoord c hl al fun γ _ u hu hu' g g' k k' e => PadicInt.ext ?_, fun w hw g k => by simp only [el w hw g k, elg]⟩
  simp only [el _ hu g k, el _ hu' g' k', elg, show eps p g' = eps p g by simp [e]]

theorem first_append {G : Type} {k n : ℕ} (l : Fin k → G → ℤ_[p]) (m : Fin n → G → ℤ_[p]) (g : G) :
    Torus.first (k.le_add_right n) (.ofAdd (Fin.append l m · g)) = .ofAdd (l · g) :=
  funext fun i => congrFun (Fin.append_left l m i) g

theorem inertia_le_N (Y : Fam D) (m : w.IsMoving) (n : w ∉ D.pR) : w.I ≤ Y.N := fun x hx => by
  lift x to D.GK using D.K_fixed x (m.toAbsoluteGalois_eq_one_of_mem_inertia hx)
  exact (LayerAuxiliary.mem_N x).2 ⟨m.toAbsoluteGalois_eq_one_of_mem_inertia hx, Y.isRep.unr x ⟨w, n, hx⟩⟩

theorem nonempty_torus (Y : Data D) (c : IsConj D.low.K D.g₀) : Nonempty (Torus Y D.low) := by
  obtain ⟨S, m₀, w, hw, nw⟩ := exists_modulus c
  replace hw : w ∈ S \ pPlaces p := ⟨hw, fun h => nw (.inl h)⟩
  obtain ⟨Q, a, m₁⟩ := exists_aux c m₀ Thick.top
  obtain ⟨s, ts, as, hs⟩ := (exists_star c m₀ a).1
  replace ts : s ∈ Tame _ (S ∪ Q) := Tame.mono (fun _ h => h.symm.imp_left And.left) ts
  obtain ⟨σ, σI, e⟩ := hs w hw
  have σN := inertia_le_N Y.toFam (m₀.good w hw).2.1 nw σI
  have ne := ne_zero_of_eq_one e
  obtain ⟨Q', a', m⟩ := exists_aux c m₁ (Thick.ne_zero ts.1 m₁.level.1 (LayerAuxiliary.eps_eq_one_of_toGQ_eq_one σN.1) ne)
  obtain ⟨t, tt, at', ht⟩ := (exists_star c m₁ a').2
  replace ts : s ∈ Tame _ (S ∪ Q ∪ Q') := Tame.mono Set.subset_union_left ts
  replace tt : t ∈ Tame _ (S ∪ Q ∪ Q') := Tame.mono Set.subset_union_right tt
  obtain ⟨ℓ, cℓ, eℓ⟩ := exists_ell c a'
  replace cℓ := coord_mono cℓ (Set.union_subset Set.subset_union_right m.level.2)
  obtain ⟨k, l, ξ, hl, hξ⟩ := Y.χ₀_eq
  refine ⟨{
    S := S ∪ Q ∪ Q', modulus := m, k := k + 3, l := Fin.append l ![ℓ, s, t], ell := .natAdd k 0, σ, σ_mem := σN
    ξ₀ := ξ.comp (Torus.first (k.le_add_right 3))
    coord := Fin.addCases (fun i => by simpa using coord_mono (hl i) m.level.2) fun i => ?_
    ell_eq := by rwa [Fin.append_right, Matrix.cons_val_zero]
    star := ⟨.natAdd k 1, by rw [Fin.append_right]; exact ⟨ts, ne⟩⟩
    ξ₀_eq := fun g => by simp only [ContinuousMonoidHom.comp_toFun, first_append, hξ]
    deep := ?_ }⟩
  swap
  · rw [Fin.append_right]; fin_cases i
    exacts [cℓ, isCoord_tame c ts as, isCoord_tame c tt at']
  rintro u ⟨h | h, n⟩
  · exact ⟨.natAdd k 2, by rw [Fin.append_right]; exact ⟨tt, (ht u ⟨h, n⟩).imp fun _ h => ⟨h.1, ne_zero_of_eq_one h.2⟩⟩⟩
  obtain ⟨φ, hφ⟩ := Place.exists_isFrob D.low.K u
  exact ⟨.natAdd k 1, by rw [Fin.append_right]; exact ⟨ts, ⟨φ, hφ.1⟩, hφ.mem_D, a'.frob u h ⟨φ, hφ.1⟩ hφ⟩⟩

theorem norm_twist (𝒯 : Torus Y L) (ξ) {η} (h : L.IsReal η) (g) : ‖((𝒯.twist ξ * η) g : Qp p) - 1‖ < 1 := by
  have mul : ∀ {x y : Qp p}, ‖x - 1‖ < 1 → ‖y - 1‖ < 1 → ‖x * y - 1‖ < 1 := fun {x y} a b => by
    rw [show x * y - 1 = x * (y - 1) + (x - 1) by ring]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt (by rwa [norm_mul, P.Log.norm_eq_one a, one_mul]) a)
  obtain ⟨n, hn⟩ := h.order
  rw [MonoidHom.mul_apply, twist_apply, Units.val_mul, Units.val_mul,
    show (L.half zq g : Qp p) = zq (D.sqrtEps (Subgroup.inclusion L.le g)).1 from rfl]
  refine mul (mul ?_ ?_) (P.Log.near_of_pow (k := n) (by rw [← Units.val_pow_eq_pow_val, hn]; simp))
  · rw [← map_one zq, ← map_sub, norm_padicIntEmbedding₅, ← PadicInt.mem_nonunits, ← IsLocalRing.mem_maximalIdeal, ← PadicInt.ker_toZMod]
    simp [D.sqrtEps_spec.2.1]
  have t : Tendsto (fun k : ℕ => p ^ k • (𝒯.π g).toAdd) atTop (nhds 0) := tendsto_pi_nhds.2 fun i => by
    simpa using (tendsto_pow_atTop_nhds_zero_of_norm_lt_one ((PadicInt.norm_lt_one_iff_dvd (p : ℤ_[p])).2 dvd_rfl)).mul_const
      ((𝒯.π g).toAdd i)
  have co : Continuous fun x : Fin 𝒯.k → ℤ_[p] => ‖(ξ (.ofAdd x) : Qp p) - 1‖ :=
    ((Units.continuous_val.comp (ξ.continuous.comp continuous_ofAdd)).sub continuous_const).norm
  obtain ⟨k, hk⟩ := (((co.tendsto' 0 0 (by simp)).comp t).eventually_lt_const one_pos).exists
  exact P.Log.near_of_pow (k := k) (by rwa [Function.comp, ofAdd_nsmul, map_pow] at hk)

end ArtinSoluble.D.TorAux
