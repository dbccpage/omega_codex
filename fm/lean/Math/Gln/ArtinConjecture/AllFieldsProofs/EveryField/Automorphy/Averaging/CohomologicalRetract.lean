import Gln.ArtinConjecture.GaloisFields.Statements.TotallyComplexFields.WeightsAndLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
set_option linter.unusedSectionVars false
open CategoryTheory
namespace ArtinAllFieldsProofs.EfAuto.AverageP

section homology
variable {k : Type} [CommRing k]

theorem homologyπ_eq_zero_iff (K : CochainComplex (ModuleCat.{0} k) ℕ) (n : ℕ) (z : K.cycles n) :
    K.homologyπ n z = 0 ↔ ∃ c : K.X ((ComplexShape.up ℕ).prev n), K.d _ n c = K.iCycles n z := by
  have e := (K.sc n).π_moduleCatCyclesIso_hom_apply z
  have ei := (K.sc n).moduleCatCyclesIso_hom_i_apply z
  constructor
  · intro h
    change (K.sc n).homologyπ z = 0 at h
    rw [h, map_zero] at e
    have hm : (K.sc n).moduleCatCyclesIso.hom z ∈ LinearMap.range (K.sc n).moduleCatToCycles :=
      (Submodule.Quotient.mk_eq_zero _).1 e.symm
    obtain ⟨c, hc⟩ := hm
    have hv := congrArg Subtype.val hc
    exact ⟨c, hv.trans ei⟩
  · rintro ⟨c, hc⟩
    have hm : (K.sc n).moduleCatCyclesIso.hom z = (K.sc n).moduleCatToCycles c :=
      Subtype.ext (ei.trans hc.symm)
    have h0 : (K.sc n).moduleCatHomologyIso.hom ((K.sc n).homologyπ z) = 0 := by
      rw [e]
      exact (Submodule.Quotient.mk_eq_zero _).2 (hm ▸ LinearMap.mem_range_self _ c)
    have := congrArg (K.sc n).moduleCatHomologyIso.inv h0
    rw [Iso.hom_inv_id_apply, map_zero] at this
    exact this
end homology

section retract
variable {k G : Type} [CommRing k] [Group G]

theorem neg_one_pow_smul_map {A B : Type} [AddCommGroup A] [AddCommGroup B] [Module k A] [Module k B] (r : B →+ A)
    (j : ℕ) (b : B) : r ((-1 : k) ^ j • b) = (-1 : k) ^ j • r b := by
  rcases neg_one_pow_eq_or k j with h | h <;> simp [h]

theorem d_comp {A B : Rep.{0} k G} (r : B →+ A) (hρ : ∀ g b, r (B.ρ g b) = A.ρ g (r b)) (i j : ℕ)
    (c : (groupCohomology.inhomogeneousCochains B).X i) :
    (groupCohomology.inhomogeneousCochains A).d i j (show (Fin i → G) → A from fun g => r (c g)) =
      fun g => r ((groupCohomology.inhomogeneousCochains B).d i j c g) := by
  by_cases hij : i + 1 = j
  · subst hij
    rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def]
    funext g
    simp only [inhomogeneousCochains.d_hom_apply, map_add, map_sum, hρ, neg_one_pow_smul_map]
  · rw [HomologicalComplex.shape _ _ _ (by simpa using hij), HomologicalComplex.shape _ _ _ (by simpa using hij)]
    funext g
    exact (map_zero r).symm

theorem kill_of_retract {A B : Rep.{0} k G} (i : A ⟶ B) (r : B →+ A) (hr : ∀ a, r (i.hom a) = a)
    (hρ : ∀ g b, r (B.ρ g b) = A.ρ g (r b)) (n : ℕ) (t : k) (h : ∀ y : groupCohomology B n, t • y = 0)
    (x : groupCohomology A n) : t • x = 0 := by
  refine groupCohomology_induction_on x (fun z => ?_)
  rw [← map_smul]
  set z' := t • z
  have hw : groupCohomology.π B n (groupCohomology.cocyclesMap (MonoidHom.id G) i n z') = 0 := by
    rw [← groupCohomology.π_map_apply, map_smul, map_smul]
    exact h _
  obtain ⟨c, hc⟩ := (homologyπ_eq_zero_iff _ n _).1 hw
  refine (homologyπ_eq_zero_iff _ n z').2 ⟨show (Fin _ → G) → A from fun g => r (c g), ?_⟩
  rw [d_comp r hρ, hc]
  have hi := congrArg (fun f => f z')
    (congrArg ConcreteCategory.hom (HomologicalComplex.cyclesMap_i (groupCohomology.cochainsMap (MonoidHom.id G) i) n))
  simp only [ConcreteCategory.comp_apply] at hi
  funext g
  change r (((groupCohomology.inhomogeneousCochains B).iCycles n)
    (HomologicalComplex.cyclesMap (groupCohomology.cochainsMap (MonoidHom.id G) i) n z') g) = _
  rw [hi]
  change r ((ModuleCat.Hom.hom ((groupCohomology.cochainsMap (MonoidHom.id G) i).f n)) _ g) = _
  rw [groupCohomology.cochainsMap_id_f_hom_eq_compLeft]
  exact hr _
end retract

section level
open ArithmeticGroupCohomology
variable {𝒢 Γ V : Type} [Group 𝒢] [Group Γ] [AddCommGroup V] [Module ℂ V]

theorem sub_mono {L1 L2 : Level ℂ 𝒢} (le : L2.K ≤ L1.K) (χ1 : ∀ k, ((L1.χ k : ℂˣ) : ℂ) = 1)
    (χ2 : ∀ k, ((L2.χ k : ℂˣ) : ℂ) = 1) {f : 𝒢 → V} (hf : f ∈ L1.sub V) : f ∈ L2.sub V := by
  intro k g
  have := hf ⟨k.1, le k.2⟩ g
  rw [χ1, one_smul] at this
  rw [χ2, one_smul]
  exact this

section avg
variable (K1 K2 : Subgroup 𝒢) [Fintype (K1 ⧸ K2.subgroupOf K1)]

def avgFun (f : 𝒢 → V) (g : 𝒢) : V :=
  ((Fintype.card (K1 ⧸ K2.subgroupOf K1) : ℂ)⁻¹) • ∑ q : K1 ⧸ K2.subgroupOf K1, f (g * ((Quotient.out q : K1) : 𝒢))

variable {K1 K2}

theorem key_out {f : 𝒢 → V} (hf : ∀ x, ∀ y ∈ K2, f (x * y) = f x) {a b : K1}
    (h : (QuotientGroup.mk a : K1 ⧸ K2.subgroupOf K1) = QuotientGroup.mk b) (x : 𝒢) :
    f (x * (a : 𝒢)) = f (x * (b : 𝒢)) := by
  have hm := QuotientGroup.eq.1 h
  rw [Subgroup.mem_subgroupOf] at hm
  have e : (b : 𝒢) = (a : 𝒢) * ((a⁻¹ * b : K1) : 𝒢) := by simp
  rw [e, ← mul_assoc, hf _ _ hm]

theorem avgFun_right {f : 𝒢 → V} (hf : ∀ x, ∀ y ∈ K2, f (x * y) = f x) (g : 𝒢) {k : 𝒢} (hk : k ∈ K1) :
    avgFun K1 K2 f (g * k) = avgFun K1 K2 f g := by
  unfold avgFun
  congr 1
  set k' : K1 := ⟨k, hk⟩
  have step : ∀ q : K1 ⧸ K2.subgroupOf K1,
      f (g * k * ((Quotient.out q : K1) : 𝒢)) = f (g * ((Quotient.out (k' • q) : K1) : 𝒢)) := by
    intro q
    have e1 : g * k * ((Quotient.out q : K1) : 𝒢) = g * ((k' * Quotient.out q : K1) : 𝒢) := by
      simp [k', mul_assoc]
    rw [e1]
    apply key_out hf
    rw [QuotientGroup.out_eq']
    conv_rhs => rw [← QuotientGroup.out_eq' q]
    rw [MulAction.Quotient.smul_mk]
    rfl
  rw [Finset.sum_congr rfl (fun q _ => step q)]
  exact Fintype.sum_equiv (MulAction.toPerm k') _ _ (fun _ => rfl)

theorem avgFun_of_inv {f : 𝒢 → V} (hf : ∀ x, ∀ y ∈ K1, f (x * y) = f x) (g : 𝒢) : avgFun K1 K2 f g = f g := by
  unfold avgFun
  have e : ∀ q : K1 ⧸ K2.subgroupOf K1, f (g * ((Quotient.out q : K1) : 𝒢)) = f g := fun q => hf g _ (Quotient.out q : K1).2
  simp only [e]
  rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    inv_mul_cancel₀ (by exact_mod_cast Fintype.card_ne_zero), one_smul]

theorem avgFun_left (φ : V →ₗ[ℂ] V) (f : 𝒢 → V) (x g : 𝒢) :
    avgFun K1 K2 (fun y => φ (f (x * y))) g = φ (avgFun K1 K2 f (x * g)) := by
  unfold avgFun
  rw [map_smul, map_sum]
  simp only [mul_assoc]
end avg

variable {T : Type} [CommRing T] [Algebra ℂ T] {L1 L2 : Level ℂ 𝒢}

def incl (le : L2.K ≤ L1.K) (χ1 : ∀ k, ((L1.χ k : ℂˣ) : ℂ) = 1) (χ2 : ∀ k, ((L2.χ k : ℂˣ) : ℂ) = 1)
    (a1 : L1.Act T) (a2 : L2.Act T)
    (compat : ∀ t, ∀ f ∈ L1.sub V, transl V (a1.op t) f = transl V (a2.op t) f) (ρ : Representation ℂ Γ V)
    (ι : Γ →* 𝒢) : AutomorphicCohomology.coefficientModule a1 ρ ι ⟶ AutomorphicCohomology.coefficientModule a2 ρ ι :=
  Rep.ofHom
    { toFun := fun f => (⟨Fn.val f, sub_mono le χ1 χ2 f.2⟩ : L2.sub V)
      map_add' := fun _ _ => rfl
      map_smul' := fun t f => Fn.ext fun g =>
        (congrFun (Fn.smul_val V a1 t f) g).trans ((congrFun (compat t (Fn.val f) f.2) g).trans
          (congrFun (Fn.smul_val V a2 t (⟨Fn.val f, sub_mono le χ1 χ2 f.2⟩ : L2.sub V)) g).symm)
      isIntertwining' := fun γ => LinearMap.ext fun f => Fn.ext fun g => rfl }

def avg (le : L2.K ≤ L1.K) (χ1 : ∀ k, ((L1.χ k : ℂˣ) : ℂ) = 1) (χ2 : ∀ k, ((L2.χ k : ℂˣ) : ℂ) = 1)
    [Fintype (L1.K ⧸ L2.K.subgroupOf L1.K)] (a1 : L1.Act T) (a2 : L2.Act T) (ρ : Representation ℂ Γ V)
    (ι : Γ →* 𝒢) : AutomorphicCohomology.coefficientModule a2 ρ ι →+ AutomorphicCohomology.coefficientModule a1 ρ ι where
  toFun f := (⟨avgFun L1.K L2.K (Fn.val (a := a2) (N := V) f), fun k g => by
    rw [χ1, one_smul]
    refine avgFun_right (fun x y hy => ?_) g k.2
    have := (show L2.sub V from f).2 ⟨y, hy⟩ x
    rw [χ2, one_smul] at this
    exact this⟩ : L1.sub V)
  map_zero' := Fn.ext (a := a1) (N := V) fun g => by
    change avgFun L1.K L2.K (fun _ => (0 : V)) g = 0
    simp [avgFun]
  map_add' f f' := Fn.ext (a := a1) (N := V) fun g => by
    change avgFun L1.K L2.K (fun y => Fn.val (a := a2) (N := V) f y + Fn.val (a := a2) (N := V) f' y) g =
      avgFun L1.K L2.K (Fn.val (a := a2) (N := V) f) g + avgFun L1.K L2.K (Fn.val (a := a2) (N := V) f') g
    simp [avgFun, Finset.sum_add_distrib, smul_add]

theorem kill_of_le (le : L2.K ≤ L1.K) [Finite (L1.K ⧸ L2.K.subgroupOf L1.K)] (χ1 : ∀ k, ((L1.χ k : ℂˣ) : ℂ) = 1)
    (χ2 : ∀ k, ((L2.χ k : ℂˣ) : ℂ) = 1) (a1 : L1.Act T) (a2 : L2.Act T)
    (compat : ∀ t, ∀ f ∈ L1.sub V, transl V (a1.op t) f = transl V (a2.op t) f) (ρ : Representation ℂ Γ V)
    (ι : Γ →* 𝒢) (n : ℕ) (t : T) (h : ∀ x : AutomorphicCohomology.coefficientCohomology a2 ρ ι n, t • x = 0) (x : AutomorphicCohomology.coefficientCohomology a1 ρ ι n) : t • x = 0 := by
  have := Fintype.ofFinite (L1.K ⧸ L2.K.subgroupOf L1.K)
  refine kill_of_retract (incl le χ1 χ2 a1 a2 compat ρ ι) (avg le χ1 χ2 a1 a2 ρ ι) (fun f => Fn.ext (a := a1) (N := V) fun g => ?_)
    (fun γ f => Fn.ext (a := a1) (N := V) fun g => ?_) n t h x
  · change avgFun L1.K L2.K (Fn.val (a := a1) (N := V) f) g = Fn.val (a := a1) (N := V) f g
    refine avgFun_of_inv (fun x y hy => ?_) g
    have := (show L1.sub V from f).2 ⟨y, hy⟩ x
    rw [χ1, one_smul] at this
    exact this
  · change avgFun L1.K L2.K (fun y => ρ γ (Fn.val (a := a2) (N := V) f ((ι γ)⁻¹ * y))) g =
      ρ γ (avgFun L1.K L2.K (Fn.val (a := a2) (N := V) f) ((ι γ)⁻¹ * g))
    exact avgFun_left (ρ γ) _ _ _

theorem transl_op_eq_of_spherical {E : CharactersWithLocalConditions.Fld} [NumberField E] {N : ℕ} {S : Finset (AdelicSymplecticBasics.Pl E)}
    {M1 M2 : Level ℂ (GLa E N)} (hsub : ∀ f ∈ M1.sub V, f ∈ M2.sub V) (a1 : M1.Act (AutomorphicCohomology.TS S N))
    (a2 : M2.Act (AutomorphicCohomology.TS S N)) (h1 : AutomorphicCohomology.IsSph a1) (h2 : AutomorphicCohomology.IsSph a2) (t : AutomorphicCohomology.TS S N) :
    ∀ f ∈ M1.sub V, transl V (a1.op t) f = transl V (a2.op t) f := by
  refine MvPolynomial.induction_on (motive := fun t => ∀ f ∈ M1.sub V, transl V (a1.op t) f = transl V (a2.op t) f) t ?_ ?_ ?_
  · intro c f hf
    change transl V (a1.op (algebraMap ℂ _ c)) f = transl V (a2.op (algebraMap ℂ _ c)) f
    rw [Level.Act.congr V (a1.alg c) hf, Level.Act.congr V (a2.alg c) (hsub f hf)]
  · intro p q hp hq f hf
    rw [Level.Act.congr V (a1.add p q) hf, Level.Act.congr V (a2.add p q) (hsub f hf), map_add, map_add,
      LinearMap.add_apply, LinearMap.add_apply, hp f hf, hq f hf]
  · intro p i hp f hf
    rw [Level.Act.congr V (a1.mul p _) hf, Level.Act.congr V (a2.mul p _) (hsub f hf), map_mul, map_mul,
      Module.End.mul_apply, Module.End.mul_apply]
    have e1 := Level.Act.congr V (h1 i) hf
    have e2 := Level.Act.congr V (h2 i) (hsub f hf)
    have m1 : transl V (a1.op (MvPolynomial.X i)) f ∈ M1.sub V := M1.transl_mem (a1.mem _) hf
    rw [e1] at m1 ⊢
    rw [e2]
    exact hp _ m1
end level

end ArtinAllFieldsProofs.EfAuto.AverageP
