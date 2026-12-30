import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.DualSteinbergSequences
import Gln.Functoriality.SmallRank.AutomorphicForms.PGL2Cohomology.Defs
import Gln.Functoriality.SmallRank.PadicGroups.ParahoricTypes.LocalFieldParahorics
section
open scoped Matrix Pointwise Classical
open ArithmeticGroupCohomology (Level PGa PGq rationalToAdelicPGL localToAdelicPGL localToAdelicGL localComponentGL prodSubgroupPGL prodGL)
noncomputable section
namespace DerivedPatching.IwahoriCharacterSystem
variable {F : Type} [Field F] [NumberField F] {S : Type} [CommRing S]
theorem block_det_eq_diagonal_entry (w : AdelicSymplecticBasics.Pl F) (j : Fin 2) (g : TameTaylorWilesSystems.Gv w 2) :
    TameTaylorWilesSystems.blockDet w (fun i : Fin 2 => i.val) j.val g = g.val j j := by
  have : Subsingleton {i : Fin 2 // i.val = j.val} := ⟨fun x y => Subtype.ext (Fin.ext (x.2.trans y.2.symm))⟩
  rw [TameTaylorWilesSystems.blockDet, Matrix.det_eq_elem_of_subsingleton _ (⟨j, rfl⟩ : {i : Fin 2 // i.val = j.val})]; rfl
theorem psi_eq (w : AdelicSymplecticBasics.Pl F) (c : TameTaylorWilesSystems.Fv w → S) (g : TameTaylorWilesSystems.Gv w 2) :
    psi w c g = c (g.val 0 0) * c (g.val 1 1)⁻¹ := by
  rw [psi, TameTaylorWilesSystems.chB, Fin.prod_univ_two, block_det_eq_diagonal_entry, block_det_eq_diagonal_entry]; rfl
theorem tame_inv {w : AdelicSymplecticBasics.Pl F} {c : TameTaylorWilesSystems.Fv w → S} (h : TameTaylorWilesSystems.IsTameChar w c) : TameTaylorWilesSystems.IsTameChar w (fun y => c y⁻¹) := by
  refine ⟨by simpa using h.1, fun x y hx hy => ?_, fun x hx => ?_⟩
  · show c (x * y)⁻¹ = c x⁻¹ * c y⁻¹
    rw [mul_inv]; exact h.2.1 _ _ (by simpa using hx) (by simpa using hy)
  · apply h.2.2
    have h1 : Valued.v x = 1 := by
      have := Valuation.map_one_add_of_lt _ hx
      simpa using this
    have h0 : x ≠ 0 := by rintro rfl; simp at h1
    have e : x⁻¹ - 1 = -(x⁻¹ * (x - 1)) := by field_simp; ring
    rw [e, Valuation.map_neg, map_mul, map_inv₀, h1]
    simpa using hx
theorem psi_props {w : AdelicSymplecticBasics.Pl F} {c : TameTaylorWilesSystems.Fv w → S} (h : TameTaylorWilesSystems.IsTameChar w c) : psi w c 1 = 1 ∧
    (∀ x ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2, ∀ y ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2, psi w c (x * y) = psi w c x * psi w c y) ∧
    ∀ (ϖ : (TameTaylorWilesSystems.Fv w)ˣ) (n : Fin 2 → ℤ), ∀ u ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2, (TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * u * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2 →
      psi w c ((TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n)⁻¹ * u * TameTaylorWilesSystems.uniformiserDiagonal₂ ϖ n) = psi w c u :=
  (TameTaylorWilesSystems.finIdx F w 2 (fun i => i.val) (fun i => i.val) 1).2.2 S 2 ![c, fun y => c y⁻¹] (by
    intro j; fin_cases j
    · exact h
    · exact tame_inv h)
theorem psi_scalar {w : AdelicSymplecticBasics.Pl F} {c : TameTaylorWilesSystems.Fv w → S} (h : TameTaylorWilesSystems.IsTameChar w c) (a : (TameTaylorWilesSystems.Fv w)ˣ)
    (ha : Matrix.GeneralLinearGroup.scalar (Fin 2) a ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ w 2) :
    psi w c (Matrix.GeneralLinearGroup.scalar (Fin 2) a) = 1 := by
  have e : ∀ (b : (TameTaylorWilesSystems.Fv w)ˣ) (i : Fin 2), (Matrix.GeneralLinearGroup.scalar (Fin 2) b).val i i = b := by
    intro b i; simp
  have := (((TameTaylorWilesSystems.finIdx F w 2 (fun i => i.val) (fun i => i.val) 1).2.1 _).1 ha).1 0 0
  rw [← map_inv, e, e, Units.val_inv_eq_inv_val, map_inv₀] at this
  have h3 : Valued.v (a : TameTaylorWilesSystems.Fv w) = 1 := le_antisymm this.1
    ((inv_le_one₀ (zero_lt_iff.2 ((Valuation.ne_zero_iff _).2 a.ne_zero))).1 this.2)
  have h4 : Valued.v (a : TameTaylorWilesSystems.Fv w)⁻¹ = 1 := by rw [map_inv₀, h3, inv_one]
  rw [psi_eq, e, e, ← h.2.1 _ _ h3 h4, mul_inv_cancel₀ a.ne_zero, h.1]
theorem cmp_loc (w : AdelicSymplecticBasics.Pl F) (x : TameTaylorWilesSystems.Gv w 2) : localComponentGL w (localToAdelicGL w x) = x :=
  Units.ext (Matrix.ext fun _ _ => AutomorphicRepresentationsGL.ev_update_self _ _ _)
theorem cmp_loc_ne {w w' : AdelicSymplecticBasics.Pl F} (h : w' ≠ w) (x : TameTaylorWilesSystems.Gv w 2) : localComponentGL w' (localToAdelicGL w x) = 1 :=
  Units.ext (Matrix.ext fun a b => (AutomorphicRepresentationsGL.ev_update_ne h _ _).trans (by
    simp [Matrix.one_apply, apply_ite (AutomorphicRepresentationsGL.ev w')]))
theorem gl_ext {g g' : ArithmeticGroupCohomology.GLa F 2} (h : ∀ w, localComponentGL w g = localComponentGL w g') : g = g' :=
  Units.ext (Matrix.ext fun a b => AutomorphicRepresentationsGL.ext_ev fun w =>
    congrArg (fun x : GL (Fin 2) (TameTaylorWilesSystems.Fv w) => x.val a b) (h w))
theorem comm_of {g g' : ArithmeticGroupCohomology.GLa F 2} (h : ∀ w, Commute (localComponentGL w g) (localComponentGL w g')) : Commute g g' :=
  gl_ext fun w => by simp only [map_mul, (h w).eq]
theorem loc_comm {w w' : AdelicSymplecticBasics.Pl F} (h : w ≠ w') (x : TameTaylorWilesSystems.Gv w 2) (y : TameTaylorWilesSystems.Gv w' 2) :
    Commute (localToAdelicGL w x) (localToAdelicGL w' y) := comm_of fun u => by
  by_cases e : u = w
  · subst e; rw [cmp_loc_ne h y]; exact Commute.one_right _
  · rw [cmp_loc_ne e x]; exact Commute.one_left _
theorem mem_prod {J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} {g : ArithmeticGroupCohomology.GLa F 2} :
    g ∈ prodGL J ↔ ∀ w, localComponentGL w g ∈ J w := by
  simp [prodGL, Subgroup.mem_iInf]
theorem loc_mem {J : ∀ w : AdelicSymplecticBasics.Pl F, Subgroup (TameTaylorWilesSystems.Gv w 2)} {w : AdelicSymplecticBasics.Pl F} {y : TameTaylorWilesSystems.Gv w 2} (h : y ∈ J w) :
    localToAdelicGL w y ∈ prodGL J := mem_prod.2 fun u => by
  by_cases e : u = w
  · subst e; rwa [cmp_loc]
  · rw [cmp_loc_ne e]; exact one_mem _
end DerivedPatching.IwahoriCharacterSystem
end
end
section
open scoped Classical
open CategoryTheory
noncomputable section
namespace DerivedPatching.UOperatorInvertibility
section coh
variable {T Γ : Type} [CommRing T] [Group Γ]
theorem pi_bij {X V : Type} [AddCommGroup V] [Module T V] (t : T) (h : Function.Bijective fun x : V => t • x) :
    Function.Bijective fun f : X → V => t • f :=
  ⟨fun _ _ e => funext fun x => h.1 (congrFun e x), fun f =>
    ⟨fun x => (h.2 (f x)).choose, funext fun x => (h.2 (f x)).choose_spec⟩⟩
theorem coh_bij (A : Rep T Γ) (t : T) (h : Function.Bijective fun x : A.V => t • x) (n : ℕ) :
    Function.Bijective fun x : groupCohomology A n => t • x := by
  let C := groupCohomology.inhomogeneousCochains A
  have hI : IsIso (t • 𝟙 C) := by
    have : ∀ i, IsIso ((t • 𝟙 C).f i) := fun i =>
      (ConcreteCategory.isIso_iff_bijective _).2 (pi_bij (X := Fin i → Γ) t h)
    exact HomologicalComplex.Hom.isIso_of_components _
  have e : HomologicalComplex.homologyMap (t • 𝟙 C) n = t • 𝟙 (C.homology n) := by
    have e0 : (HomologicalComplex.shortComplexFunctor (ModuleCat T) _ n).map (t • 𝟙 C) = t • 𝟙 (C.sc n) := by
      ext <;> rfl
    rw [HomologicalComplex.homologyMap, e0, ShortComplex.homologyMap_smul, ShortComplex.homologyMap_id]
    rfl
  have hb : Function.Bijective (HomologicalComplex.homologyMap (t • 𝟙 C) n).hom :=
    ConcreteCategory.bijective_of_isIso (HomologicalComplex.homologyMap (t • 𝟙 C) n)
  rw [e] at hb
  exact hb
end coh
section hecke
variable {A M H : Type} [CommRing A] [AddCommGroup M] [Module A M] [Group H]
  (ρ : Representation A H M) {J P : Subgroup H} {s ω : H} {m : M}
structure BruhatData (J P : Subgroup H) (s ω : H) : Prop where
  le : J ≤ P
  sP : s ∈ P
  sJ : s ∉ J
  nm : ∀ u, u ∈ J ↔ ω * u * ω⁻¹ ∈ J
  br : ∀ p ∈ P, p ∉ J → ∃ x ∈ J, ∃ y ∈ J, p = x * s * y
def IsFixedBySubgroup₄ (J : Subgroup H) (m : M) : Prop := ∀ u ∈ J, ρ u m = m
abbrev ConjugateIntersectionSubgroup₂ (J : Subgroup H) (s ω : H) : Subgroup J := TameTaylorWilesSystems.cap J J (s * ω)
abbrev BruhatCosetQuotient (J P : Subgroup H) : Type := P ⧸ J.subgroupOf P
theorem mem_iwahori_conj_inf_iff (h : BruhatData J P s ω) (x : J) : x ∈ ConjugateIntersectionSubgroup₂ J s ω ↔ s⁻¹ * x * s ∈ J := by
  change x ∈ (J.map (MulAut.conj (s * ω)).toMonoidHom).subgroupOf J ↔ _
  rw [Subgroup.mem_subgroupOf, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, e⟩
    have e' : s⁻¹ * (x : H) * s = ω * y * ω⁻¹ := by
      rw [← e]; simp [MulAut.conj_apply]; group
    rw [e']; exact (h.nm y).1 hy
  · intro hx
    refine ⟨ω⁻¹ * (s⁻¹ * x * s) * ω, (h.nm _).2 (by simpa [mul_assoc] using hx), ?_⟩
    simp [MulAut.conj_apply]; group
variable {ρ}
theorem rep_eq (hm : IsFixedBySubgroup₄ ρ J m) {p p' : P} (e : (p : BruhatCosetQuotient J P) = p') : ρ p m = ρ p' m := by
  have h : (p⁻¹ * p' : P) ∈ J.subgroupOf P := QuotientGroup.eq.1 e
  have h' : ((p : H)⁻¹ * p' : H) ∈ J := by simpa using Subgroup.mem_subgroupOf.1 h
  have e2 : (p' : H) = p * ((p : H)⁻¹ * p') := by group
  rw [e2, map_mul, Module.End.mul_apply, hm _ h']
variable (ρ J P) in
def trc [Fintype (BruhatCosetQuotient J P)] : M →ₗ[A] M := ∑ y : BruhatCosetQuotient J P, ρ (y.out : P)
theorem coset_trace_apply [Fintype (BruhatCosetQuotient J P)] (m : M) : trc ρ J P m = ∑ y : BruhatCosetQuotient J P, ρ (y.out : P) m := by
  simp [trc]
theorem coset_trace_invariant [Fintype (BruhatCosetQuotient J P)] (hm : IsFixedBySubgroup₄ ρ J m) (p : P) : ρ p (trc ρ J P m) = trc ρ J P m := by
  rw [coset_trace_apply, map_sum, ← Equiv.sum_comp (MulAction.toPerm p) fun y : BruhatCosetQuotient J P => ρ (y.out : P) m]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Module.End.mul_apply, ← map_mul]
  have e : ((p * y.out : P) : BruhatCosetQuotient J P) = (MulAction.toPerm p) y := by
    conv_rhs => rw [← QuotientGroup.out_eq' y]
    rfl
  have e2 := rep_eq hm (e.trans (QuotientGroup.out_eq' _).symm)
  simpa using e2
theorem coset_trace_of_fixed [Fintype (BruhatCosetQuotient J P)] (h : ∀ p : P, ρ p m = m) :
    trc ρ J P m = ((Fintype.card (BruhatCosetQuotient J P) : ℕ) : A) • m := by
  simp [coset_trace_apply, h, Finset.card_univ, Nat.cast_smul_eq_nsmul]
def bm (h : BruhatData J P s ω) : Option (J ⧸ ConjugateIntersectionSubgroup₂ J s ω) → BruhatCosetQuotient J P
  | none => ((1 : P) : BruhatCosetQuotient J P)
  | some c => ((⟨c.out.1 * s, P.mul_mem (h.le c.out.2) h.sP⟩ : P) : BruhatCosetQuotient J P)
theorem bm_bijective (h : BruhatData J P s ω) : Function.Bijective (bm h) := by
  have hs : ∀ x ∈ J, x * s ∉ J := fun x hx e => h.sJ (by simpa using J.mul_mem (J.inv_mem hx) e)
  constructor
  · rintro (_ | c) (_ | c') e
    · rfl
    · have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)
      exact (hs _ c'.out.2 (by simpa using this)).elim
    · have := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e.symm)
      exact (hs _ c.out.2 (by simpa using this)).elim
    · have h1 := Subgroup.mem_subgroupOf.1 (QuotientGroup.eq.1 e)
      have h2 : c.out⁻¹ * c'.out ∈ ConjugateIntersectionSubgroup₂ J s ω := (mem_iwahori_conj_inf_iff h _).2 (by
        convert h1 using 1
        simp [mul_assoc])
      rw [← QuotientGroup.out_eq' c, ← QuotientGroup.out_eq' c', QuotientGroup.eq.2 h2]
  · intro y
    obtain ⟨⟨p, hp⟩, rfl⟩ := QuotientGroup.mk_surjective y
    by_cases hJ : p ∈ J
    · refine ⟨none, QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 (by simpa using hJ))⟩
    · obtain ⟨x, hx, y, hy, rfl⟩ := h.br p hp hJ
      refine ⟨some ((⟨x, hx⟩ : J) : J ⧸ ConjugateIntersectionSubgroup₂ J s ω), QuotientGroup.eq.2 (Subgroup.mem_subgroupOf.2 ?_)⟩
      have h1 := (mem_iwahori_conj_inf_iff h _).1 (QuotientGroup.eq.1 (QuotientGroup.out_eq' ((⟨x, hx⟩ : J) : J ⧸ ConjugateIntersectionSubgroup₂ J s ω)))
      have := J.mul_mem h1 hy
      convert this using 1
      simp [mul_assoc]
theorem coset_trace_eq_add_sum (h : BruhatData J P s ω) [Fintype (BruhatCosetQuotient J P)] [Fintype (J ⧸ ConjugateIntersectionSubgroup₂ J s ω)] (hm : IsFixedBySubgroup₄ ρ J m) :
    trc ρ J P m = m + ∑ c : J ⧸ ConjugateIntersectionSubgroup₂ J s ω, ρ (c.out.1 * s) m := by
  rw [coset_trace_apply, ← (bm_bijective h).sum_comp fun y : BruhatCosetQuotient J P => ρ (y.out : P) m, Fintype.sum_option]
  congr 1
  · have := rep_eq hm (QuotientGroup.out_eq' (bm h none))
    rw [this]
    simp
  · refine Finset.sum_congr rfl fun c _ => ?_
    exact (rep_eq hm (QuotientGroup.out_eq' (bm h (some c)))).trans rfl
def IwahoriDoubleCosetOperator₂ (ρ : Representation A H M) (J : Subgroup H) (s ω : H) [Fintype (J ⧸ ConjugateIntersectionSubgroup₂ J s ω)] (m : M) : M :=
  ∑ c : J ⧸ ConjugateIntersectionSubgroup₂ J s ω, ρ (c.out.1 * (s * ω)) m
theorem fixed_normalizer_apply (h : BruhatData J P s ω) (hm : IsFixedBySubgroup₄ ρ J m) : IsFixedBySubgroup₄ ρ J (ρ ω m) := fun u hu => by
  have e : u * ω = ω * (ω⁻¹ * u * ω) := by group
  have h2 : ω⁻¹ * u * ω ∈ J := (h.nm _).2 (by simpa [mul_assoc] using hu)
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hm _ h2]
theorem fx_rho_omega_inv (h : BruhatData J P s ω) (hm : IsFixedBySubgroup₄ ρ J m) : IsFixedBySubgroup₄ ρ J (ρ ω⁻¹ m) := fun u hu => by
  have e : u * ω⁻¹ = ω⁻¹ * (ω * u * ω⁻¹) := by group
  rw [← Module.End.mul_apply, ← map_mul, e, map_mul, Module.End.mul_apply, hm _ ((h.nm _).1 hu)]
theorem rep_inv_apply_apply₂ (x : M) : ρ ω⁻¹ (ρ ω x) = x := by
  rw [← Module.End.mul_apply, ← map_mul]; simp
theorem rho_omega_rho_omega_inv (x : M) : ρ ω (ρ ω⁻¹ x) = x := by
  rw [← Module.End.mul_apply, ← map_mul]; simp
theorem iwahoriDoubleCosetOperator_eq_trace_sub (h : BruhatData J P s ω) [Fintype (BruhatCosetQuotient J P)] [Fintype (J ⧸ ConjugateIntersectionSubgroup₂ J s ω)] (hm : IsFixedBySubgroup₄ ρ J m) :
    IwahoriDoubleCosetOperator₂ ρ J s ω m = trc ρ J P (ρ ω m) - ρ ω m := by
  rw [coset_trace_eq_add_sum h (fixed_normalizer_apply h hm), add_sub_cancel_left, IwahoriDoubleCosetOperator₂]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [← mul_assoc, map_mul, Module.End.mul_apply]
theorem fixed_coset_trace [Fintype (BruhatCosetQuotient J P)] (h : J ≤ P) (hm : IsFixedBySubgroup₄ ρ J m) : IsFixedBySubgroup₄ ρ J (trc ρ J P m) := fun u hu =>
  coset_trace_invariant (J := J) (p := ⟨u, h hu⟩) hm
theorem iwahoriDoubleCosetOperator_bijective_on_fixed (h : BruhatData J P s ω) [Fintype (J ⧸ ConjugateIntersectionSubgroup₂ J s ω)] (r : A)
    (hr : r * ((Fintype.card (J ⧸ ConjugateIntersectionSubgroup₂ J s ω) : ℕ) : A) = 1) :
    (∀ m m', IsFixedBySubgroup₄ ρ J m → IsFixedBySubgroup₄ ρ J m' → IwahoriDoubleCosetOperator₂ ρ J s ω m = IwahoriDoubleCosetOperator₂ ρ J s ω m' → m = m') ∧
    ∀ n, IsFixedBySubgroup₄ ρ J n → ∃ m, IsFixedBySubgroup₄ ρ J m ∧ IwahoriDoubleCosetOperator₂ ρ J s ω m = n := by
  have : Finite (BruhatCosetQuotient J P) := Finite.of_surjective _ (bm_bijective h).2
  let := Fintype.ofFinite (BruhatCosetQuotient J P)
  have hc : ((Fintype.card (BruhatCosetQuotient J P) : ℕ) : A) = (Fintype.card (J ⧸ ConjugateIntersectionSubgroup₂ J s ω) : ℕ) + 1 := by
    rw [← Fintype.card_of_bijective (bm_bijective h), Fintype.card_option]; simp
  constructor
  · intro m m' hm hm' e
    rw [iwahoriDoubleCosetOperator_eq_trace_sub h hm, iwahoriDoubleCosetOperator_eq_trace_sub h hm'] at e
    have hn : IsFixedBySubgroup₄ ρ J (ρ ω m - ρ ω m') := fun u hu => by
      rw [map_sub, fixed_normalizer_apply h hm u hu, fixed_normalizer_apply h hm' u hu]
    have e1 : trc ρ J P (ρ ω m - ρ ω m') = ρ ω m - ρ ω m' := by
      rw [map_sub]; exact sub_eq_sub_iff_sub_eq_sub.1 e
    have hp : ∀ p : P, ρ p (ρ ω m - ρ ω m') = ρ ω m - ρ ω m' := fun p => by
      have := coset_trace_invariant hn p
      rwa [e1] at this
    have e2 := coset_trace_of_fixed (J := J) hp
    rw [e1, hc] at e2
    have e3 : ρ ω m - ρ ω m' = 0 := by
      have : (r * ((Fintype.card (J ⧸ ConjugateIntersectionSubgroup₂ J s ω) : ℕ) : A)) • (ρ ω m - ρ ω m') = 0 := by
        linear_combination (norm := module) -r • e2
      rwa [hr, one_smul] at this
    have := congrArg (ρ ω⁻¹) (sub_eq_zero.1 e3)
    rwa [rep_inv_apply_apply₂, rep_inv_apply_apply₂] at this
  · intro n hn
    have hm' : IsFixedBySubgroup₄ ρ J (r • trc ρ J P n - n) := fun u hu => by
      rw [map_sub, map_smul, fixed_coset_trace h.le hn u hu, hn u hu]
    refine ⟨ρ ω⁻¹ (r • trc ρ J P n - n), fx_rho_omega_inv h hm', ?_⟩
    rw [iwahoriDoubleCosetOperator_eq_trace_sub h (fx_rho_omega_inv h hm'), rho_omega_rho_omega_inv, map_sub, map_smul, coset_trace_of_fixed (J := J) (coset_trace_invariant hn), hc]
    have hT : (r * ((Fintype.card (J ⧸ ConjugateIntersectionSubgroup₂ J s ω) : ℕ) : A)) • trc ρ J P n = trc ρ J P n := by
      rw [hr, one_smul]
    linear_combination (norm := module) hT
end hecke
end DerivedPatching.UOperatorInvertibility
end
end
section
open scoped Classical Matrix
noncomputable section
namespace DerivedPatching.UOperatorInvertibility
variable {K : Type} [Field K] [NumberField K] {v : AdelicSymplecticBasics.Pl K}
theorem memI (g : TameTaylorWilesSystems.Gv v 2) : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ↔ (Valued.v (g.val 0 0) ≤ 1 ∧ Valued.v (g.val 0 1) ≤ 1 ∧
    Valued.v (g.val 1 1) ≤ 1 ∧ Valued.v (g.val 1 0) < 1) ∧ Valued.v g.val.det = 1 := by
  rw [show TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 = TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun i : Fin 2 => i.val) from TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_parahoricUnitGroup, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_parahoricOrder]
  constructor
  · rintro ⟨⟨h1, h2⟩, hd⟩
    exact ⟨⟨h1 0 0, h1 0 1, h1 1 1, h2 1 0 (by simp)⟩, hd⟩
  · rintro ⟨⟨a, b, c, d⟩, hd⟩
    refine ⟨⟨?_, ?_⟩, hd⟩
    · simp only [Fin.forall_fin_two]; exact ⟨⟨a, b⟩, d.le, c⟩
    · simp only [Fin.forall_fin_two]; simpa using d
theorem mem_maximal_compact_iff (g : TameTaylorWilesSystems.Gv v 2) : g ∈ TameTaylorWilesSystems.Kx v 2 ↔ (Valued.v (g.val 0 0) ≤ 1 ∧ Valued.v (g.val 0 1) ≤ 1 ∧
    Valued.v (g.val 1 1) ≤ 1 ∧ Valued.v (g.val 1 0) ≤ 1) ∧ Valued.v g.val.det = 1 := by
  rw [show TameTaylorWilesSystems.Kx v 2 = TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v (fun _ : Fin 2 => 0) from TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_parahoricUnitGroup, TameTaylorWilesSystems.ParahoricHeckeTheory.mem_parahoricOrder]
  constructor
  · rintro ⟨⟨h1, _⟩, hd⟩
    exact ⟨⟨h1 0 0, h1 0 1, h1 1 1, h1 1 0⟩, hd⟩
  · rintro ⟨⟨a, b, c, d⟩, hd⟩
    refine ⟨⟨?_, fun _ _ h => absurd h (lt_irrefl _)⟩, hd⟩
    simp only [Fin.forall_fin_two]; exact ⟨⟨a, b⟩, d, c⟩
def swapMatrix₄ : TameTaylorWilesSystems.Gv v 2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def om (p : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.Gv v 2 := ⟨!![0, 1; (p : TameTaylorWilesSystems.Fv v), 0], !![0, (p : TameTaylorWilesSystems.Fv v)⁻¹; 1, 0],
  by simp [Matrix.one_fin_two], by simp [Matrix.one_fin_two]⟩
def nx (t : TameTaylorWilesSystems.Fv v) : TameTaylorWilesSystems.Gv v 2 := ⟨!![1, t; 0, 1], !![1, -t; 0, 1], by simp [Matrix.one_fin_two],
  by simp [Matrix.one_fin_two]⟩
def ub (a b d : TameTaylorWilesSystems.Fv v) (h : a * d ≠ 0) : TameTaylorWilesSystems.Gv v 2 := Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; 0, d] (by
  simpa [Matrix.det_fin_two_of] using h)
theorem swap_mul_mul_swap_fin_two {R : Type} [CommRing R] (x : Matrix (Fin 2) (Fin 2) R) :
    !![0, 1; 1, 0] * x * !![0, 1; 1, 0] = !![x 1 1, x 1 0; x 0 1, x 0 0] := by
  rw [Matrix.eta_fin_two x]; simp
theorem atkin_lehner_matrix_conj {R : Type} [Field R] (p : R) (x : Matrix (Fin 2) (Fin 2) R) :
    !![0, 1; p, 0] * x * !![0, p⁻¹; 1, 0] = !![x 1 1, x 1 0 * p⁻¹; p * x 0 1, x 0 0 * (p * p⁻¹)] := by
  rw [Matrix.eta_fin_two x]; simp [mul_assoc, mul_left_comm]
theorem weyl_swap_conj_val (g : TameTaylorWilesSystems.Gv v 2) : ((swapMatrix₄ : TameTaylorWilesSystems.Gv v 2)⁻¹ * g * swapMatrix₄).val = !![g.val 1 1, g.val 1 0; g.val 0 1, g.val 0 0] := by
  have e : ((swapMatrix₄ : TameTaylorWilesSystems.Gv v 2)⁻¹).val = !![0, 1; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, e]; exact swap_mul_mul_swap_fin_two _
theorem atkin_lehner_conj_val (p : (TameTaylorWilesSystems.Fv v)ˣ) (g : TameTaylorWilesSystems.Gv v 2) : (om p * g * (om p)⁻¹).val =
    !![g.val 1 1, g.val 1 0 * (p : TameTaylorWilesSystems.Fv v)⁻¹; (p : TameTaylorWilesSystems.Fv v) * g.val 0 1, g.val 0 0] := by
  have e : ((om p)⁻¹).val = !![0, (p : TameTaylorWilesSystems.Fv v)⁻¹; 1, 0] := rfl
  rw [Units.val_mul, Units.val_mul, e]
  have := atkin_lehner_matrix_conj (p : TameTaylorWilesSystems.Fv v) g.val
  rwa [mul_inv_cancel₀ p.ne_zero, mul_one] at this
theorem diagonalPowerOnSet_eq_swap_mul (p : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet p (TameTaylorWilesSystems.firstS 2 1) = swapMatrix₄ * om p := by
  refine Units.ext ?_
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂, TameTaylorWilesSystems.firstS, swapMatrix₄, om, Matrix.mul_apply, Fin.sum_univ_two]
theorem div_le {p : (TameTaylorWilesSystems.Fv v)ˣ} (hp : TameTaylorWilesSystems.Unif p) (x : TameTaylorWilesSystems.Fv v) :
    Valued.v (x * (p : TameTaylorWilesSystems.Fv v)⁻¹) ≤ 1 ↔ Valued.v x < 1 := by
  have h0 : Valued.v (p : TameTaylorWilesSystems.Fv v) ≠ 0 := (Valuation.ne_zero_iff _).2 p.ne_zero
  have h1 : Valued.v (p : TameTaylorWilesSystems.Fv v) < 1 := by
    rw [hp, ← WithZero.exp_zero, WithZero.exp_lt_exp]; omega
  rw [map_mul, map_inv₀, ← div_eq_mul_inv, div_le_one₀ (zero_lt_iff.2 h0)]
  refine ⟨fun h => h.trans_lt h1, fun h => ?_⟩
  rw [hp]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.le_exp_of_lt h
theorem mul_lt {p : (TameTaylorWilesSystems.Fv v)ˣ} (hp : TameTaylorWilesSystems.Unif p) (x : TameTaylorWilesSystems.Fv v) :
    Valued.v ((p : TameTaylorWilesSystems.Fv v) * x) < 1 ↔ Valued.v x ≤ 1 := by
  rw [← div_le hp, mul_comm (p : TameTaylorWilesSystems.Fv v) x, mul_assoc, mul_inv_cancel₀ p.ne_zero, mul_one]
theorem mem_iwahori_iff_entries₂ {g : TameTaylorWilesSystems.Gv v 2} {a b c d : TameTaylorWilesSystems.Fv v} (e : g.val = !![a, b; c, d]) : g ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ↔
    (Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 ∧ Valued.v d ≤ 1 ∧ Valued.v c < 1) ∧ Valued.v (a * d - b * c) = 1 := by
  rw [memI, e, Matrix.det_fin_two_of]; exact Iff.rfl
theorem mem_maximal_compact_iff_entries {g : TameTaylorWilesSystems.Gv v 2} {a b c d : TameTaylorWilesSystems.Fv v} (e : g.val = !![a, b; c, d]) : g ∈ TameTaylorWilesSystems.Kx v 2 ↔
    (Valued.v a ≤ 1 ∧ Valued.v b ≤ 1 ∧ Valued.v d ≤ 1 ∧ Valued.v c ≤ 1) ∧ Valued.v (a * d - b * c) = 1 := by
  rw [mem_maximal_compact_iff, e, Matrix.det_fin_two_of]; exact Iff.rfl
theorem det_atkin_lehner_conj_identity {R : Type} [Field R] {p : R} (a b c d : R) (h : p ≠ 0) :
    d * a - c * p⁻¹ * (p * b) = a * d - b * c := by field_simp
theorem fac {R : Type} [Field R] (a b c d : R) (h : c ≠ 0) :
    !![1, a * c⁻¹; 0, 1] * !![0, 1; 1, 0] * !![c, d; 0, b - a * d * c⁻¹] = !![a, b; c, d] := by
  simp
  field_simp
  ring_nf
  simp
theorem nx_mem_iwahori {t : TameTaylorWilesSystems.Fv v} (h : Valued.v t ≤ 1) : nx t ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 :=
  (mem_iwahori_iff_entries₂ rfl).2 ⟨⟨by simp, h, by simp, by simp⟩, by simp⟩
theorem bn {p : (TameTaylorWilesSystems.Fv v)ˣ} (hp : TameTaylorWilesSystems.Unif p) : BruhatData (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.Kx v 2) swapMatrix₄ (om p) where
  le g hg := by
    obtain ⟨⟨a, b, c, d⟩, e⟩ := (memI g).1 hg
    exact (mem_maximal_compact_iff g).2 ⟨⟨a, b, c, d.le⟩, e⟩
  sP := (mem_maximal_compact_iff_entries rfl).2 ⟨⟨by simp, by simp, by simp, by simp⟩, by simp⟩
  sJ h := by
    have := ((mem_iwahori_iff_entries₂ (g := swapMatrix₄) rfl).1 h).1.2.2.2
    simp at this
  nm u := by
    rw [mem_iwahori_iff_entries₂ (atkin_lehner_conj_val p u), mem_iwahori_iff_entries₂ (Matrix.eta_fin_two u.val), div_le hp, mul_lt hp, det_atkin_lehner_conj_identity _ _ _ _ p.ne_zero]
    tauto
  br g hg hJ := by
    obtain ⟨⟨ha, hb, hd, hc⟩, hdet⟩ := (mem_maximal_compact_iff_entries (Matrix.eta_fin_two g.val)).1 hg
    have hc1 : Valued.v (g.val 1 0) = 1 := by
      by_contra h
      exact hJ ((mem_iwahori_iff_entries₂ (Matrix.eta_fin_two g.val)).2 ⟨⟨ha, hb, hd, lt_of_le_of_ne hc h⟩, hdet⟩)
    have hc0 : g.val 1 0 ≠ 0 := fun h => by rw [h, map_zero] at hc1; exact zero_ne_one hc1
    have hq : Valued.v (g.val 0 0 * (g.val 1 0)⁻¹) ≤ 1 := by simpa [hc1] using ha
    have hb' : Valued.v (g.val 0 1 - g.val 0 0 * g.val 1 1 * (g.val 1 0)⁻¹) ≤ 1 :=
      Valuation.map_sub_le _ hb (by simpa [hc1] using mul_le_one' ha hd)
    have hm : g.val 1 0 * (g.val 0 1 - g.val 0 0 * g.val 1 1 * (g.val 1 0)⁻¹) =
        -(g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0) := by
      field_simp; ring
    have hn : g.val 1 0 * (g.val 0 1 - g.val 0 0 * g.val 1 1 * (g.val 1 0)⁻¹) ≠ 0 := by
      rw [← (Valuation.ne_zero_iff Valued.v), hm, Valuation.map_neg, hdet]; exact one_ne_zero
    refine ⟨nx _, nx_mem_iwahori hq, ub _ _ _ hn, (mem_iwahori_iff_entries₂ rfl).2 ⟨⟨hc, hd, hb', by simp⟩, ?_⟩, Units.ext ?_⟩
    · rw [mul_zero, sub_zero, hm, Valuation.map_neg]; exact hdet
    · rw [Units.val_mul, Units.val_mul]
      exact (Matrix.eta_fin_two g.val).trans (fac _ _ _ _ hc0).symm
theorem cap_iff {p : (TameTaylorWilesSystems.Fv v)ˣ} (hp : TameTaylorWilesSystems.Unif p) (y : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) :
    y ∈ ConjugateIntersectionSubgroup₂ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) swapMatrix₄ (om p) ↔ Valued.v (y.1.val 0 1) < 1 := by
  rw [mem_iwahori_conj_inf_iff (bn hp), mem_iwahori_iff_entries₂ (weyl_swap_conj_val y.1)]
  obtain ⟨⟨a, b, c, d⟩, e⟩ := (mem_iwahori_iff_entries₂ (Matrix.eta_fin_two y.1.val)).1 y.2
  refine ⟨fun h => h.1.2.2.2, fun h => ⟨⟨c, d.le, a, h⟩, ?_⟩⟩
  rw [← e]; congr 1; ring
theorem d_one {y : TameTaylorWilesSystems.Gv v 2} (h : y ∈ TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) : Valued.v (y.val 1 1) = 1 := by
  obtain ⟨⟨a, b, c, d⟩, e⟩ := (mem_iwahori_iff_entries₂ (Matrix.eta_fin_two y.val)).1 h
  have h1 : Valued.v (y.val 1 1 * y.val 0 0) = 1 := by
    by_contra hn
    have hl : Valued.v (y.val 0 0 * y.val 1 1) < 1 := by
      rw [mul_comm]; exact lt_of_le_of_ne (by simpa using mul_le_one' c a) hn
    have hr : Valued.v (y.val 0 1 * y.val 1 0) < 1 := by
      rw [map_mul]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.mul_lt_r b d
    exact (Valuation.map_sub_lt _ hl hr).ne e
  rw [map_mul] at h1
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.eq_one_of_mul c a h1
theorem nx_inv_mul_entry_zero_one (t : TameTaylorWilesSystems.Fv v) (y : TameTaylorWilesSystems.Gv v 2) : ((nx t)⁻¹ * y).val 0 1 = y.val 0 1 - t * y.val 1 1 := by
  have e : ((nx t)⁻¹).val = !![1, -t; 0, 1] := rfl
  rw [Units.val_mul, e, Matrix.mul_apply, Fin.sum_univ_two]
  simp [sub_eq_add_neg]
theorem card_iwahori_double_coset_eq_absNorm {p : (TameTaylorWilesSystems.Fv v)ˣ} (hp : TameTaylorWilesSystems.Unif p) :
    Nat.card (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ⧸ ConjugateIntersectionSubgroup₂ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) swapMatrix₄ (om p)) = Ideal.absNorm v.asIdeal := by
  rw [← AutomorphyLiftingStatement.card_res]
  let lf := Function.surjInv (IsLocalRing.residue_surjective (R := v.adicCompletionIntegers K))
  have hl : ∀ t, IsLocalRing.residue _ (lf t) = t := Function.surjInv_eq _
  let nJ : v.adicCompletionIntegers K → TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 := fun z => ⟨nx z.1, nx_mem_iwahori z.2⟩
  refine (Nat.card_eq_of_bijective (fun t => ((nJ (lf t) : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ⧸ ConjugateIntersectionSubgroup₂ (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) swapMatrix₄ (om p)))
    ⟨fun t t' e => ?_, fun c => ?_⟩).symm
  · have h1 := (cap_iff hp _).1 (QuotientGroup.eq.1 e)
    have h3 : Valued.v ((lf t').1 - (lf t).1 * 1) < 1 :=
      (congrArg Valued.v (nx_inv_mul_entry_zero_one (lf t).1 (nx (lf t').1))).symm.trans_lt h1
    rw [mul_one] at h3
    have := (TameTaylorWilesSystems.ParahoricHeckeTheory.res_eq (w := Valued.v) (x := lf t') (y := lf t)).2 h3
    exact ((hl t').symm.trans (this.trans (hl t))).symm
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective c
    have hd := d_one y.2
    have hd0 : y.1.val 1 1 ≠ 0 := fun h => by rw [h, map_zero] at hd; exact zero_ne_one hd
    obtain ⟨⟨_, b, _, _⟩, _⟩ := (mem_iwahori_iff_entries₂ (Matrix.eta_fin_two y.1.val)).1 y.2
    have hz : Valued.v (y.1.val 0 1 * (y.1.val 1 1)⁻¹) ≤ 1 := by simpa [hd] using b
    let z : v.adicCompletionIntegers K := ⟨_, hz⟩
    refine ⟨IsLocalRing.residue _ z, QuotientGroup.eq.2 ((cap_iff hp _).2 ?_)⟩
    have h3 := (TameTaylorWilesSystems.ParahoricHeckeTheory.res_eq (w := Valued.v) (x := lf (IsLocalRing.residue _ z)) (y := z)).1 (hl _)
    have e2 : y.1.val 0 1 - (lf (IsLocalRing.residue _ z)).1 * y.1.val 1 1 =
        -(((lf (IsLocalRing.residue _ z)).1 - y.1.val 0 1 * (y.1.val 1 1)⁻¹) * y.1.val 1 1) := by
      field_simp; ring
    refine (congrArg Valued.v ((nx_inv_mul_entry_zero_one (lf (IsLocalRing.residue _ z)).1 y.1).trans e2)).trans_lt ?_
    rw [Valuation.map_neg, map_mul, hd, mul_one]
    exact h3
end DerivedPatching.UOperatorInvertibility
end
end
section

open scoped Matrix Classical
open ArithmeticGroupCohomology (PGa localToAdelicPGL localToAdelicGL localComponentGL)
noncomputable section
namespace DerivedPatching.IwahoriInclusionTrace
variable {F : Type} [Field F] [NumberField F] (v : AdelicSymplecticBasics.Pl F) (A : Type) [CommRing A]
def localRightTranslation : Representation A (TameTaylorWilesSystems.Gv v 2) (PGa F → A) where
  toFun g := LinearMap.funLeft A A (· * localToAdelicPGL v g)
  map_one' := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft]
  map_mul' g h := LinearMap.ext fun f => funext fun x => by simp [LinearMap.funLeft, mul_assoc]
variable {v A}
theorem rho_apply (g : TameTaylorWilesSystems.Gv v 2) (f : PGa F → A) (x : PGa F) : localRightTranslation v A g f x = f (x * localToAdelicPGL v g) := rfl
theorem hecke_operator_apply_eq_sum {U V : Subgroup (TameTaylorWilesSystems.Gv v 2)} {g : TameTaylorWilesSystems.Gv v 2} [Fintype (U ⧸ TameTaylorWilesSystems.cap U V g)] (f : PGa F → A) (x : PGa F) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g f x = ∑ c : U ⧸ TameTaylorWilesSystems.cap U V g, f (x * localToAdelicPGL v ((c.out : U) * g)) := by
  rw [TameTaylorWilesSystems.hkR, finsum_eq_sum_of_fintype, LinearMap.sum_apply, Finset.sum_apply]
  exact Finset.sum_congr rfl fun c _ => by simp [rho_apply, mul_assoc]
theorem hecke_operator_apply_mul_right {U V : Subgroup (TameTaylorWilesSystems.Gv v 2)} {g : TameTaylorWilesSystems.Gv v 2} (hf : Finite (U ⧸ TameTaylorWilesSystems.cap U V g)) (h : PGa F)
    (hc : ∀ y, Commute h (localToAdelicPGL v y)) (f : PGa F → A) (x : PGa F) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g f (x * h) = TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g (fun z => f (z * h)) x := by
  let := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  rw [hecke_operator_apply_eq_sum, hecke_operator_apply_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc, mul_assoc, (hc _).eq]
theorem hecke_operator_apply_mul_left {U V : Subgroup (TameTaylorWilesSystems.Gv v 2)} {g : TameTaylorWilesSystems.Gv v 2} (hf : Finite (U ⧸ TameTaylorWilesSystems.cap U V g)) (h : PGa F)
    (f : PGa F → A) (x : PGa F) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g f (h * x) = TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g (fun z => f (h * z)) x := by
  let := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  rw [hecke_operator_apply_eq_sum, hecke_operator_apply_eq_sum]
  exact Finset.sum_congr rfl fun c _ => by rw [mul_assoc]
theorem hecke_operator_comm_of_ne_places {w : AdelicSymplecticBasics.Pl F} (hw : w ≠ v) {U V : Subgroup (TameTaylorWilesSystems.Gv v 2)} {g : TameTaylorWilesSystems.Gv v 2}
    {U' V' : Subgroup (TameTaylorWilesSystems.Gv w 2)} {g' : TameTaylorWilesSystems.Gv w 2} (hf : Finite (U ⧸ TameTaylorWilesSystems.cap U V g))
    (hf' : Finite (U' ⧸ TameTaylorWilesSystems.cap U' V' g')) (f : PGa F → A) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g (TameTaylorWilesSystems.hkR (localRightTranslation w A) U' V' 1 g' f) =
      TameTaylorWilesSystems.hkR (localRightTranslation w A) U' V' 1 g' (TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g f) := by
  let := Fintype.ofFinite (U ⧸ TameTaylorWilesSystems.cap U V g)
  let := Fintype.ofFinite (U' ⧸ TameTaylorWilesSystems.cap U' V' g')
  funext x
  simp only [hecke_operator_apply_eq_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ => ?_
  rw [mul_assoc, mul_assoc]
  exact congrArg (fun t => f (x * t)) ((IwahoriCharacterSystem.loc_comm hw.symm _ _).map Matrix.ProjGenLinGroup.mk).eq
theorem hk_mem {U V : Subgroup (TameTaylorWilesSystems.Gv v 2)} {g : TameTaylorWilesSystems.Gv v 2} (hf : Finite (U ⧸ TameTaylorWilesSystems.cap U V g)) {m : PGa F → A}
    (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) V 1) : TameTaylorWilesSystems.hkR (localRightTranslation v A) U V 1 g m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) U 1 := by
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.heckeOperator_eq_sum_cosetOrbitFinset hf hm]; exact TameTaylorWilesSystems.ParahoricHeckeTheory.orb_inv hf hm
theorem hecke_operator_conj_eq {K : Subgroup (TameTaylorWilesSystems.Gv v 2)} {δ k : TameTaylorWilesSystems.Gv v 2} (hk : k ∈ K) (hf : Finite (K ⧸ TameTaylorWilesSystems.cap K K δ))
    (hf' : Finite (K ⧸ TameTaylorWilesSystems.cap K K (k * δ * k⁻¹))) {m : PGa F → A} (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) K 1) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) K K 1 (k * δ * k⁻¹) m = TameTaylorWilesSystems.hkR (localRightTranslation v A) K K 1 δ m := by
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.heckeOperator_eq_sum_cosetOrbitFinset hf' hm, TameTaylorWilesSystems.ParahoricHeckeTheory.heckeOperator_eq_sum_cosetOrbitFinset hf hm]
  have e : TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset K K (k * δ * k⁻¹) = TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset K K δ := by
    ext x
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset hf', TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset hf]
    have e1 : ((k * δ * k⁻¹ : TameTaylorWilesSystems.Gv v 2) : TameTaylorWilesSystems.Gv v 2 ⧸ K) = k • (δ : TameTaylorWilesSystems.Gv v 2 ⧸ K) := by
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq]
      simpa [mul_assoc] using K.inv_mem hk
    constructor
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * k, mul_mem hu hk, by rw [e1, mul_smul]⟩
    · rintro ⟨u, hu, rfl⟩
      exact ⟨u * k⁻¹, mul_mem hu (inv_mem hk), by rw [e1, mul_smul, inv_smul_smul]⟩
  rw [e]
theorem hecke_operator_central_eq_self {K : Subgroup (TameTaylorWilesSystems.Gv v 2)} {z : TameTaylorWilesSystems.Gv v 2} (hz : z ∈ Subgroup.center (TameTaylorWilesSystems.Gv v 2))
    (h1 : localToAdelicPGL v z = 1) (hf : Finite (K ⧸ TameTaylorWilesSystems.cap K K z)) {m : PGa F → A} (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) K 1) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) K K 1 z m = m := by
  rw [TameTaylorWilesSystems.ParahoricHeckeTheory.heckeOperator_eq_sum_cosetOrbitFinset hf hm]
  have e : TameTaylorWilesSystems.ParahoricHeckeTheory.cosetOrbitFinset K K z = {(z : TameTaylorWilesSystems.Gv v 2 ⧸ K)} := by
    ext x
    rw [TameTaylorWilesSystems.ParahoricHeckeTheory.mem_cosetOrbitFinset hf, Finset.mem_singleton]
    constructor
    · rintro ⟨u, hu, rfl⟩
      rw [MulAction.Quotient.smul_mk, QuotientGroup.eq, smul_eq_mul]
      have : z * u = u * z := (Subgroup.mem_center_iff.1 hz u).symm
      rw [← this]; simpa [mul_assoc] using hu
    · rintro rfl
      exact ⟨1, one_mem _, one_smul _ _⟩
  rw [e, Finset.sum_singleton, TameTaylorWilesSystems.ParahoricHeckeTheory.rb_coset_eq_apply hm]
  funext x
  rw [rho_apply, h1, mul_one]
variable (v) in
def localSwapMatrix : TameTaylorWilesSystems.Gv v 2 := ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp,
  by rw [Matrix.mul_fin_two, Matrix.one_fin_two]; simp⟩
theorem swapMatrix_inv_eq_self : (localSwapMatrix v)⁻¹ = localSwapMatrix v := rfl
theorem iwahori_le_integralGL_two : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 ≤ TameTaylorWilesSystems.Kx v 2 := by
  rw [show TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 = _ from TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _, show TameTaylorWilesSystems.Kx v 2 = _ from TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _]
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.Pb_le_Pb_of_lt_imp_lt fun i j h => absurd h (lt_irrefl _)
theorem swapMatrix_mem_integralGL : localSwapMatrix v ∈ TameTaylorWilesSystems.Kx v 2 := by
  refine ((TameTaylorWilesSystems.finIdx F v 2 (fun _ => 0) (fun _ => 0) 1).2.1 _).2 ⟨fun i j => ?_, fun _ _ h => absurd h (lt_irrefl _)⟩
  rw [swapMatrix_inv_eq_self]
  fin_cases i <;> fin_cases j <;> simp [localSwapMatrix]
theorem mon_sw : TameTaylorWilesSystems.Mon (localSwapMatrix v) :=
  ⟨Equiv.swap 0 1, fun i j h => by fin_cases i <;> fin_cases j <;> simp_all [localSwapMatrix]⟩
theorem mon_diagonalPowerOnSet (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) (S : Finset (Fin 2)) : TameTaylorWilesSystems.Mon (TameTaylorWilesSystems.diagonalPowerOnSet ϖ S) :=
  ⟨1, fun i j h => Matrix.diagonal_apply_ne _ h⟩
theorem f21 : TameTaylorWilesSystems.firstS 2 1 = {0} := by decide
theorem l21 : TameTaylorWilesSystems.lastIndices 2 1 = {1} := by decide
theorem d0_val (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)).val = !![(ϖ : TameTaylorWilesSystems.Fv v), 0; 0, 1] := by
  rw [f21]; ext i j; fin_cases i <;> fin_cases j <;> simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂]
theorem d1_val (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) : (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.lastIndices 2 1)).val = !![1, 0; 0, (ϖ : TameTaylorWilesSystems.Fv v)] := by
  rw [l21]; ext i j; fin_cases i <;> fin_cases j <;> simp [TameTaylorWilesSystems.diagonalPowerOnSet, TameTaylorWilesSystems.uniformiserDiagonal₂]
theorem sw_mul_diS_first_eq_diS_last_mul_sw (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) : localSwapMatrix v * TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) = TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.lastIndices 2 1) * localSwapMatrix v := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, d0_val, d1_val]
  show !![0, 1; 1, 0] * _ = _ * !![0, 1; 1, 0]
  simp
theorem z_eq (ϖ : (TameTaylorWilesSystems.Fv v)ˣ) : TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * (localSwapMatrix v * (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * localSwapMatrix v)) =
    Matrix.GeneralLinearGroup.scalar (Fin 2) ϖ := by
  refine Units.ext ?_
  rw [Units.val_mul, Units.val_mul, Units.val_mul, d0_val]
  show _ * (!![0, 1; 1, 0] * (_ * !![0, 1; 1, 0])) = _
  ext i j; fin_cases i <;> fin_cases j <;> simp
theorem loc_cen {z : TameTaylorWilesSystems.Gv v 2} (hz : z ∈ Subgroup.center (TameTaylorWilesSystems.Gv v 2)) : localToAdelicPGL v z = 1 := by
  show Matrix.ProjGenLinGroup.mk (localToAdelicGL v z) = 1
  rw [Matrix.ProjGenLinGroup.mk_eq_one, Subgroup.mem_center_iff]
  refine fun g => (IwahoriCharacterSystem.comm_of fun u => ?_).eq
  by_cases e : u = v
  · subst e; rw [IwahoriCharacterSystem.cmp_loc]; exact Subgroup.mem_center_iff.1 hz _
  · rw [IwahoriCharacterSystem.cmp_loc_ne e]; exact Commute.one_right _
theorem b21 : TameTaylorWilesSystems.b2 2 1 = fun i : Fin 2 => i.val := by funext i; fin_cases i <;> rfl
theorem parahoric_eq_integralGL_two : TameTaylorWilesSystems.Par v (TameTaylorWilesSystems.b2 2 2) = TameTaylorWilesSystems.Kx v 2 := by
  ext x
  have e := fun b : Fin 2 → ℕ => (TameTaylorWilesSystems.finIdx F v 2 b b 1).2.1 x
  rw [e, e]
  exact ⟨fun h => ⟨h.1, fun i j h => absurd h (lt_irrefl _)⟩, fun h => ⟨h.1, fun i j hh => by simp [TameTaylorWilesSystems.b2] at hh⟩⟩
theorem iso_le {m : PGa F → A} (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) (TameTaylorWilesSystems.Kx v 2) 1) : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 :=
  TameTaylorWilesSystems.ParahoricHeckeTheory.iso_iff.2 fun u hu => TameTaylorWilesSystems.ParahoricHeckeTheory.iso_iff.1 hm u (iwahori_le_integralGL_two hu)
theorem hI_one {m : PGa F → A} (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1) : TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 1 m = m :=
  hecke_operator_central_eq_self (one_mem _) (map_one _) (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) hm
variable {ϖ : (TameTaylorWilesSystems.Fv v)ˣ} (hab : (Ideal.absNorm v.asIdeal : A) = 1)
include hab
theorem iwahoriHecke_swap_eq_self_of_spherical {m : PGa F → A} (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) (TameTaylorWilesSystems.Kx v 2) 1) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (localSwapMatrix v) m = m := by
  have e : TameTaylorWilesSystems.IwahoriSubgroup₃ v 2 = TameTaylorWilesSystems.ParahoricHeckeTheory.IwahoriParahoric 2 := TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _
  have e' : TameTaylorWilesSystems.Kx v 2 = TameTaylorWilesSystems.ParahoricHeckeTheory.ParahoricUnitGroup Valued.v fun _ => 0 := TameTaylorWilesSystems.ParahoricHeckeTheory.par_eq _
  rw [e]
  exact TameTaylorWilesSystems.ParahoricHeckeTheory.hkR_trivial_of_IP (e ▸ e' ▸ iwahori_le_integralGL_two) (TameTaylorWilesSystems.ParahoricHeckeTheory.dq_cast_eq_zero_of_absNorm_eq_one A hab) (e' ▸ hm) mon_sw (e' ▸ swapMatrix_mem_integralGL)
theorem tr_eq (hϖ : TameTaylorWilesSystems.Unif ϖ) {m : PGa F → A} (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.Kx v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 1 m = m + TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (localSwapMatrix v) m := by
  obtain ⟨⟨w, hS, h1, hT⟩, -⟩ := TameTaylorWilesSystems.h2 F v 2 1 A _ (localRightTranslation v A) ϖ hab (by norm_num) hϖ
  rw [b21] at hT
  have hpc : (Finset.univ : Finset (Fin 2)).powersetCard 1 = {{0}, {1}} := by decide
  have h0 : w {0} = localSwapMatrix v := by
    obtain ⟨π, e, hπ⟩ := hS {0} rfl
    rw [Finset.map_singleton, l21, Finset.singleton_inj] at hπ
    have hπ0 : π 0 = 1 := hπ
    have hπ1 : π 1 = 0 := by
      have := π.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
      rw [hπ0] at this
      generalize π 1 = t at this
      revert t; decide
    refine Units.ext ?_
    rw [e]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [localSwapMatrix, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, hπ0, hπ1]
  rw [l21] at h1
  rw [hT m hm, hpc, Finset.sum_pair (by decide), h0, h1, hI_one hm, add_comm]
theorem rel_A {m : PGa F → A} (hm : m ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1))
      (TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (localSwapMatrix v)
        (TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1))
          (TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (localSwapMatrix v) m))) = m := by
  have H1 := TameTaylorWilesSystems.h1 F v 2 A _ (localRightTranslation v A) hab
  have M1 : TameTaylorWilesSystems.Mon (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * localSwapMatrix v) := TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃.mul (mon_diagonalPowerOnSet _ _) mon_sw
  have M2 : TameTaylorWilesSystems.Mon (localSwapMatrix v * (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1) * localSwapMatrix v)) := TameTaylorWilesSystems.ParahoricHeckeTheory.IsMonomialMatrix₃.mul mon_sw M1
  rw [H1 _ _ (mon_diagonalPowerOnSet _ _) mon_sw m hm, H1 _ _ mon_sw M1 m hm, H1 _ _ (mon_diagonalPowerOnSet _ _) M2 m hm, z_eq]
  exact hecke_operator_central_eq_self (by rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨ϖ, rfl⟩)
    (loc_cen (by rw [Matrix.GeneralLinearGroup.center_eq_range_scalar]; exact ⟨ϖ, rfl⟩)) (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) hm
theorem iwahoriHecke_relation_swap_diagonalPower (hϖ : TameTaylorWilesSystems.Unif ϖ) {y : PGa F → A} (hy : y ∈ TameTaylorWilesSystems.Iso (localRightTranslation v A) (TameTaylorWilesSystems.Kx v 2) 1) :
    TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.Kx v 2) (TameTaylorWilesSystems.Kx v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y =
      TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y +
      TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (localSwapMatrix v)
        (TameTaylorWilesSystems.hkR (localRightTranslation v A) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) (TameTaylorWilesSystems.IwahoriSubgroup₃ v 2) 1 (TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) y) := by
  have H1 := TameTaylorWilesSystems.h1 F v 2 A _ (localRightTranslation v A) hab
  have hyI := iso_le hy
  obtain ⟨-, h2⟩ := TameTaylorWilesSystems.h2 F v 2 2 A _ (localRightTranslation v A) ϖ hab le_rfl hϖ
  have h3 := h2 1 (by norm_num) y (by rw [parahoric_eq_integralGL_two]; exact hy)
  rw [parahoric_eq_integralGL_two] at h3
  have hpc : (TameTaylorWilesSystems.lastIndices 2 2).powersetCard 1 = {TameTaylorWilesSystems.firstS 2 1, TameTaylorWilesSystems.lastIndices 2 1} := by decide
  rw [hpc, Finset.sum_pair (by decide)] at h3
  have hc := hecke_operator_conj_eq (δ := TameTaylorWilesSystems.diagonalPowerOnSet ϖ (TameTaylorWilesSystems.firstS 2 1)) swapMatrix_mem_integralGL (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) (TameTaylorWilesSystems.ParahoricHeckeTheory.fin_idx _ _ _) hy
  rw [sw_mul_diS_first_eq_diS_last_mul_sw, mul_assoc, mul_inv_cancel, mul_one] at hc
  rw [← hc, h3, H1 _ _ mon_sw (mon_diagonalPowerOnSet _ _) y hyI, sw_mul_diS_first_eq_diS_last_mul_sw, ← H1 _ _ (mon_diagonalPowerOnSet _ _) mon_sw y hyI, iwahoriHecke_swap_eq_self_of_spherical hab hy]
end DerivedPatching.IwahoriInclusionTrace
end
end
