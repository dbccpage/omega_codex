import Gln.ArtinConjecture.SolubleLayers.LinearMethod.GaloisRepresentations.GaloisForms.Defs
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Basic
noncomputable section
namespace ArtinSoluble.L.Rep.Polar
open Matrix Lines
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {A R ν ι κ : Type} [CommRing A] [CommRing R] [Algebra A R]
  [Fintype ν] [DecidableEq ν] [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
  {S T T' Z : Set (Place p)} {Q : ι → Marked p} {W W' : MatRep K.toSubgroup ν R} {ℓ : ι → ν → R}
set_option linter.unusedSectionVars false

theorem half_pos [Nonempty ν] (h : TotallyComplex K.toSubgroup) : 0 < half K ν := by
  have h0 : K.toSubgroup.index ≠ 0 := Subgroup.FiniteIndex.index_ne_zero
  have h1 : K.toSubgroup.index ≠ 1 := fun e => h 1 (by rw [Subgroup.index_eq_one.1 e]; trivial)
  exact Nat.mul_pos Fintype.card_pos (by omega)

theorem det_smul (M : GModel A W T Z κ) (a : κ → R) (c : κ → Chain K R ν) : M.det (fun i => a i • c i) = (∏ i, a i) * M.det c := by
  rw [show ∏ i, a i = ∏ i : Fin M.n ⊕ κ, Sum.elim 1 a i by simp, GModel.det, GModel.det, ← det_mul_column]
  congr 1
  ext (i | i) j
  · simp
  · simp only [fromRows_apply_inr, of_apply, Sum.elim_inr]
    rw [Finsupp.sum_smul_index' (by simp)]
    simp [smul_vecMul, Finsupp.sum, Finset.mul_sum]

theorem smul_mem_forms [Nonempty ν] (h : TotallyComplex K.toSubgroup) (a : R) {d} (hd : d ∈ forms A W S Q ℓ) :
    a • d ∈ forms A W S Q ℓ := by
  obtain ⟨M, c, hc, rfl⟩ := hd
  let b : Fin (half K ν) → R := Pi.mulSingle ⟨0, half_pos h⟩ a
  refine ⟨M, fun i => b i • c i, fun i => Submodule.smul_mem _ _ (hc i), funext fun J => ?_⟩
  rw [Pi.smul_apply, smul_eq_mul, show a = ∏ i : _ ⊕ ι, Sum.elim b 1 i by simp [b], GModel.num, GModel.num, ← det_smul]
  congr 1
  funext i
  cases i <;> simp

theorem regular_tate [IsLocalRing A] (h : Regular A W S) : Regular A (W.tate A) S := by
  refine ⟨h.odd, h.complex, h.level, h.tame, h.rep.tate h.level.pPlaces_subset, eq_top_iff.2 fun m _ => ?_,
    fun w hw => by simpa using (h.inv w hw).symm⟩
  have : Submodule.span R (Set.range W) ≤ (Submodule.span R (Set.range (W.tate A))).comap (transposeLinearEquiv ν ν R R).toLinearMap := by
    refine Submodule.span_le.2 (Set.range_subset_iff.2 fun g => ?_)
    refine (Submodule.smul_mem_iff_of_isUnit (Submodule.span R _) (epsChar K.toSubgroup A R g⁻¹).isUnit).1 (Submodule.subset_span ⟨g⁻¹, ?_⟩)
    rw [MatRep.tate_apply, inv_inv]; rfl
  exact this (x := mᵀ) (h.spans ▸ trivial)

variable {σ : 𝔾 p} {e : K.toSubgroup ≃* K.toSubgroup} (he : ∀ g, (e g : 𝔾 p) = σ * g * σ⁻¹)
include he

theorem e_smul (g : K.toSubgroup) (z : Place p) : σ • g • z = e g • σ • z := by simp [Subgroup.smul_def, he, mul_smul]

theorem e_symm (g) : (e.symm g : 𝔾 p) = σ⁻¹ * g * σ⁻¹⁻¹ := by
  obtain ⟨g, rfl⟩ := e.surjective g
  simp [he, mul_assoc]

theorem e_mem (g : 𝔾 p) : σ * g * σ⁻¹ ∈ K.toSubgroup ↔ g ∈ K.toSubgroup :=
  ⟨fun h => by simpa only [e_symm he, mul_assoc, inv_inv, inv_mul_cancel, mul_one, inv_mul_cancel_left] using (e.symm ⟨_, h⟩).2,
    fun h => he ⟨g, h⟩ ▸ (e _).2⟩

theorem subgroupRetraction_conj (g : 𝔾 p) : inK K.toSubgroup (σ * g * σ⁻¹) = e (inK K.toSubgroup g) := by
  by_cases h : g ∈ K.toSubgroup
  · rw [inK_of_mem h, inK_of_mem ((e_mem he g).2 h)]; exact Subtype.ext (he ⟨g, h⟩).symm
  · rw [inK, inK, dif_neg h, dif_neg (mt (e_mem he g).1 h), map_one]

theorem e_cont : Continuous e := continuous_induced_rng.2 (by simp only [Function.comp_def, he]; fun_prop)

theorem mem_H1 (hW : ∀ g, W' g = W (e g)) (hT : ∀ w, σ • w ∈ T ↔ w ∈ T') (hZ : ∀ w, σ • w ∈ Z ↔ w ∈ Z) {M : Type} [AddCommGroup M]
    [Module R M] [Module A M] [IsScalarTower A R M] {b} (hb : b ∈ W.H1 A T Z M) : (fun t => b (σ • t.1, σ • t.2)) ∈ W'.H1 A T' Z M := by
  have hb : IsSymbol _ _ _ _ b := hb
  refine ⟨fun z z' hz => hb.zero _ _ (by simpa only [hZ] using hz),
    fun z a z' a' z'' a'' => hb.add _ ((hZ _).2 a) _ ((hZ _).2 a') _ ((hZ _).2 a''), fun x z z' => ?_,
    fun z a x ⟨w, hw, hx⟩ => ?_, fun z a => ?_⟩ <;> simp only [e_smul he]
  · rw [MatRep.tensor_apply, hW]; exact hb.equiv _ _ _
  · exact hb.unr _ ((hZ _).2 a) _ ⟨σ • w, by rwa [hT], he x ▸ Place.conj_mem_I_smul.2 hx⟩
  · exact (hb.cont _ ((hZ _).2 a)).comp (e_cont he)

theorem exists_model (hT : ∀ w, σ • w ∈ T ↔ w ∈ T') (hZ : ∀ w, σ • w ∈ Z ↔ w ∈ Z) (M : GModel A W T Z κ) :
    ∃ M' : GModel A (W.pull e.toMonoidHom) T' Z κ, ∀ c, M.det c = M'.det fun i => (c i).equivMapDomain e.symm.toEquiv := by
  refine ⟨⟨σ⁻¹ • M.z, (hZ _).1 (by simpa using M.mem), M.n, M.B, fun t => M.u (σ • t.1, σ • t.2), fun N _ _ _ _ => ?_⟩, fun c => ?_⟩
  · have P := M.presents N
    refine ⟨fun x hx => mem_H1 he (fun _ => rfl) hT hZ (P.1 hx), fun x hx y hy h => P.2.1 hx hy (funext fun t => ?_), fun b hb => ?_⟩
    · simpa using congrFun h (σ⁻¹ • t.1, σ⁻¹ • t.2)
    · obtain ⟨x, hx, h⟩ := P.2.2 (mem_H1 (W' := W) (T' := T) (e_symm he) (by simp) (fun w => by simp [← hT])
        (fun w => by rw [← hZ]; simp) hb)
      exact ⟨x, hx, funext fun t => by simpa using congrFun h (σ • t.1, σ • t.2)⟩
  · simp [GModel.det, e_smul he]

theorem mem_primes (w : Place p) : σ • w ∈ primes K.toSubgroup (fun i => σ • Q i) ↔ w ∈ primes K.toSubgroup Q := by
  simp only [Set.mem_iUnion]
  refine exists_congr fun i => ⟨fun ⟨g, hg, h⟩ => ⟨_, (e.symm ⟨g, hg⟩).2, ?_⟩, fun ⟨g, hg, h⟩ => ⟨_, (e ⟨g, hg⟩).2, ?_⟩⟩
  · rw [Marked.smul_w] at h; simp [e_symm he, mul_smul, h]
  · simp [he, mul_smul, h]

variable (hS : ∀ w, σ • w ∈ S ↔ w ∈ S)
include hS

theorem forms_conj : forms A W S (fun i => σ • Q i) ℓ ⊆ forms A (W.pull e.toMonoidHom) S Q ℓ := by
  rintro _ ⟨M, c, hc, rfl⟩
  obtain ⟨M', hM⟩ := exists_model (T' := S ∪ primes K Q) he (fun w => or_congr (hS w) (mem_primes he w)) (by simp [hS]) M
  have : cycles W ≤ (cycles (W.pull e.toMonoidHom)).comap (Finsupp.domLCongr e.symm.toEquiv).toLinearMap := by
    refine Submodule.span_le.2 fun c ⟨v, hv, h⟩ => Submodule.subset_span ⟨σ⁻¹ • v, by simpa, fun g hg => ?_, by simpa using h.zero⟩
    simpa [Place.mem_D_smul, he] using h.mem (e g) (by simpa using hg)
  refine ⟨M', _, fun i => this (hc i), funext fun J => (hM _).trans (congrArg _ (funext ?_))⟩
  rintro (i | i)
  · rfl
  · by_cases h : i ∈ J <;> simp [h, subgroupRetraction_conj he]

theorem isRep_conj (h : W.IsRep A S) : (W.pull e.toMonoidHom).IsRep A S :=
  ⟨h.p_mem, fun i j => (h.cont i j).comp (e_cont he), fun x ⟨w, hw, hx⟩ =>
    h.unr (e x) ⟨σ • w, by rwa [hS], he x ▸ Place.conj_mem_I_smul.2 hx⟩⟩

theorem regular_conj (h : Regular A W S) : Regular A (W.pull e.toMonoidHom) S := by
  have key (W : MatRep K.toSubgroup ν R) (w : Place p) : localInv (W.pull e.toMonoidHom).lin w = localInv W.lin (σ • w) :=
    Submodule.ext fun x => e.toEquiv.forall_congr fun g => imp_congr_left (by simp [← e_smul he])
  have t : (W.pull e.toMonoidHom).tate A = (W.tate A).pull e.toMonoidHom := MonoidHom.ext fun g => by
    have : epsChar K.toSubgroup A R (e g) = epsChar K.toSubgroup A R g := by unfold epsChar; split <;> simp [he]
    simp [MatRep.tate_apply, this]
  refine ⟨h.odd, h.complex, h.level, h.tame, isRep_conj he hS h.rep, ?_, fun w hw => ?_⟩
  · exact (congrArg _ (e.surjective.range_comp W)).trans h.spans
  · rw [t, key, key]; exact h.inv _ ((hS w).2 hw)

theorem inCoset_conj {H : Subgroup K.toSubgroup} {γ} (hH : ∀ g ∈ H, e g ∈ H) (h : InCoset S Q H γ) :
    InCoset S (fun i => σ • Q i) H (e γ) where
  deep i := (h.deep i).conj (e_mem he)
  not_mem i := mt (hS _).1 (h.not_mem i)
  inj i j g hg k := h.inj i j _ (e.symm ⟨g, hg⟩).2 (by simp only [Marked.smul_w] at k; simp [e_symm he, mul_smul, k])
  le i g hg := (e_mem (e_symm he) g).1 (h.le i (by simpa [Place.mem_D_smul] using hg))
  frob i := by simpa [subgroupRetraction_conj he] using hH _ (h.frob i)

end ArtinSoluble.L.Rep.Polar
