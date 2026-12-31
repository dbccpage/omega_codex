import Gln.ArtinConjecture.AllFieldsProofs.AutomorphicForms.BettiBound.Statement
set_option autoImplicit false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArtinAllFieldsLemmas.JO3_d11_ClassLine

section eig
variable {W : Type} [AddCommGroup W] [Module ℂ W]

theorem gen_mul {A B : Module.End ℂ W} (hc : Commute A B) {a b : ℂ} {x : W}
    (ha : x ∈ Module.End.maxGenEigenspace A a) (hb : x ∈ Module.End.maxGenEigenspace B b) :
    x ∈ Module.End.maxGenEigenspace (A * B) (a * b) := by
  obtain ⟨k, hk⟩ := (Module.End.mem_maxGenEigenspace A a x).1 ha
  obtain ⟨l, hl⟩ := (Module.End.mem_maxGenEigenspace B b x).1 hb
  have e : A * B - (a * b) • (1 : Module.End ℂ W) = A * (B - b • 1) + b • (A - a • 1) := by
    rw [mul_sub, mul_smul_comm, mul_one, smul_sub, smul_smul, mul_comm b a]
    abel
  have hAb : Commute A (B - b • 1) := hc.sub_right ((Commute.one_right A).smul_right b)
  have hAa : Commute A (A - a • 1) := (Commute.refl A).sub_right ((Commute.one_right A).smul_right a)
  have hba : Commute (B - b • 1) (A - a • 1) :=
    (hAb.symm).sub_right ((Commute.one_right _).smul_right a)
  have hXY : Commute (A * (B - b • 1)) (b • (A - a • 1)) := (hAa.mul_left hba).smul_right b
  refine (Module.End.mem_maxGenEigenspace _ _ x).2 ⟨l + k, ?_⟩
  rw [e, hXY.add_pow, LinearMap.sum_apply]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [← (Nat.cast_commute _ _).eq, Module.End.mul_apply]
  by_cases h : l ≤ i
  · rw [(hXY.pow_pow i _).eq, Module.End.mul_apply, hAb.mul_pow, Module.End.mul_apply,
      Module.End.pow_map_zero_of_le h hl, map_zero, map_zero, map_zero]
  · rw [Module.End.mul_apply, smul_pow, LinearMap.smul_apply, Module.End.pow_map_zero_of_le (by omega) hk,
      smul_zero, map_zero, map_zero]

theorem pow_restr {A : Module.End ℂ W} {p : Submodule ℂ W} (hA : ∀ x ∈ p, A x ∈ p) (a : ℂ) (k : ℕ) (x : p) :
    ((((A.restrict hA) - a • 1) ^ k) x).1 = ((A - a • 1) ^ k) x.1 := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
    rfl

theorem gen_restr {A : Module.End ℂ W} {p : Submodule ℂ W} (hA : ∀ x ∈ p, A x ∈ p) (a : ℂ) (x : p) :
    x ∈ Module.End.maxGenEigenspace (A.restrict hA) a ↔ x.1 ∈ Module.End.maxGenEigenspace A a := by
  simp only [Module.End.mem_maxGenEigenspace]
  exact exists_congr fun k => by rw [← pow_restr hA a k x]; exact ZeroMemClass.coe_eq_zero.symm

end eig

section prod
variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : ι → Type} [∀ i, Group (H i)] (U : ∀ i, Subgroup (H i))
  {W : Type} [AddCommGroup W] [Module ℂ W] (π : Representation ℂ (∀ i, H i) W)

def op (g : ∀ i, H i) : Module.End ℂ W :=
  π.asAlgebraHom (ArithmeticGroupCohomology.dbl ℂ (MonoidHom.id _) (Subgroup.pi Set.univ U) g)

def productFixedVectors : Submodule ℂ W := ⨅ g : ↥(Subgroup.pi Set.univ U), LinearMap.ker (π g.1 - 1)

theorem mem_productFixedVectors {v : W} : v ∈ productFixedVectors U π ↔ ∀ k : ∀ i, H i, (∀ i, k i ∈ U i) → π k v = v := by
  simp only [productFixedVectors, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.sub_apply, Module.End.one_apply, sub_eq_zero,
    Subtype.forall, Subgroup.mem_pi, Set.mem_univ, forall_const]

theorem mk_pi {a b : ∀ i, H i} (h : ∀ i, (a i : H i ⧸ U i) = (b i : H i ⧸ U i)) :
    (a : (∀ i, H i) ⧸ Subgroup.pi Set.univ U) = (b : (∀ i, H i) ⧸ Subgroup.pi Set.univ U) :=
  QuotientGroup.eq.2 fun i _ => QuotientGroup.eq.1 (h i)

theorem mk_pi_inj {a b : ∀ i, H i} (h : (a : (∀ i, H i) ⧸ Subgroup.pi Set.univ U) = (b : (∀ i, H i) ⧸ Subgroup.pi Set.univ U))
    (i : ι) : (a i : H i ⧸ U i) = (b i : H i ⧸ U i) :=
  QuotientGroup.eq.2 (QuotientGroup.eq.1 h i (Set.mem_univ i))

theorem cls_fix {v : W} (hv : v ∈ productFixedVectors U π) {a b : ∀ i, H i} (h : ∀ i, (a i : H i ⧸ U i) = (b i : H i ⧸ U i)) :
    π a v = π b v := by
  have e : π (a⁻¹ * b) v = v := (mem_productFixedVectors U π).1 hv _ fun i => QuotientGroup.eq.1 (h i)
  conv_lhs => rw [← e]
  rw [← Module.End.mul_apply, ← map_mul, mul_inv_cancel_left]

variable (fin : ∀ i (t : H i), (MulAction.orbit (U i) (t : H i ⧸ U i)).Finite)

def orb (g : ∀ i, H i) : Finset (∀ i, H i ⧸ U i) := Fintype.piFinset fun i => (fin i (g i)).toFinset

theorem mem_orb {g : ∀ i, H i} {c : ∀ i, H i ⧸ U i} :
    c ∈ orb U fin g ↔ ∀ i, c i ∈ MulAction.orbit (U i) (g i : H i ⧸ U i) := by
  simp [orb]

theorem op_apply (g : ∀ i, H i) {v : W} (hv : v ∈ productFixedVectors U π) :
    op U π g v = ∑ c ∈ orb U fin g, π (fun i => (c i).out) v := by
  classical
  have him : MulAction.orbit ↥(Subgroup.pi Set.univ U) (g : (∀ i, H i) ⧸ Subgroup.pi Set.univ U) =
      ↑((orb U fin g).image fun c => ((fun i => (c i).out : ∀ i, H i) : (∀ i, H i) ⧸ Subgroup.pi Set.univ U)) := by
    ext q
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, mem_orb]
    constructor
    · rintro ⟨⟨k, hk⟩, rfl⟩
      refine ⟨fun i => ((k i * g i : H i) : H i ⧸ U i), fun i => ⟨⟨k i, hk i (Set.mem_univ i)⟩, rfl⟩, ?_⟩
      exact mk_pi U fun i => QuotientGroup.out_eq' _
    · rintro ⟨c, hc, rfl⟩
      choose k hk using hc
      refine ⟨⟨fun i => (k i).1, fun i _ => (k i).2⟩, mk_pi U fun i => ?_⟩
      exact (hk i).trans (QuotientGroup.out_eq' _).symm
  rw [op, ArithmeticGroupCohomology.dbl, him, finsum_mem_coe_finset, map_sum, LinearMap.sum_apply,
    Finset.sum_image fun a _ b _ h => funext fun i => by
      simpa only [QuotientGroup.out_eq'] using mk_pi_inj U h i]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Representation.asAlgebraHom_single, one_smul]
  exact cls_fix U π hv fun i => mk_pi_inj U (QuotientGroup.out_eq' _) i

include fin in
theorem op_mem (g : ∀ i, H i) {v : W} (hv : v ∈ productFixedVectors U π) : op U π g v ∈ productFixedVectors U π := by
  refine (mem_productFixedVectors U π).2 fun k hk => ?_
  rw [op_apply U π fin g hv, map_sum]
  refine Finset.sum_bij' (fun c _ i => (⟨k i, hk i⟩ : U i) • c i) (fun c _ i => (⟨k i, hk i⟩ : U i)⁻¹ • c i)
    (fun c hc => (mem_orb U fin).2 fun i => MulAction.mem_orbit_of_mem_orbit _ ((mem_orb U fin).1 hc i))
    (fun c hc => (mem_orb U fin).2 fun i => MulAction.mem_orbit_of_mem_orbit _ ((mem_orb U fin).1 hc i))
    (fun c _ => funext fun i => inv_smul_smul _ _) (fun c _ => funext fun i => smul_inv_smul _ _) fun c _ => ?_
  rw [← Module.End.mul_apply, ← map_mul]
  refine cls_fix U π hv fun i => ?_
  show ((k i * (c i).out : H i) : H i ⧸ U i) = (((⟨k i, hk i⟩ : U i) • c i).out : H i ⧸ U i)
  rw [QuotientGroup.out_eq']
  conv_rhs => rw [← QuotientGroup.out_eq' (c i)]
  rfl

theorem orb_one {i : ι} {q : H i ⧸ U i} (h : q ∈ MulAction.orbit (U i) ((1 : H i) : H i ⧸ U i)) :
    q = ((1 : H i) : H i ⧸ U i) := by
  obtain ⟨u, rfl⟩ := h
  exact QuotientGroup.eq.2 (by simp)

include fin in
theorem op_mul {g h : ∀ i, H i} (hd : ∀ i, g i = 1 ∨ h i = 1) {v : W} (hv : v ∈ productFixedVectors U π) :
    op U π (g * h) v = op U π g (op U π h v) := by
  classical
  rw [op_apply U π fin g (op_mem U π fin h hv), op_apply U π fin h hv, op_apply U π fin (g * h) hv]
  simp only [map_sum]
  rw [← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun p _ i => (((p.1 i).out * (p.2 i).out : H i) : H i ⧸ U i)) ?_ ?_ ?_ ?_
  · intro p hp
    obtain ⟨h1, h2⟩ := Finset.mem_product.1 hp
    refine (mem_orb U fin).2 fun i => ?_
    rcases hd i with e | e
    · have o := orb_one U (e ▸ (mem_orb U fin).1 h1 i)
      have m : (p.1 i).out ∈ U i := by
        simpa using QuotientGroup.eq.1 (((QuotientGroup.out_eq' (p.1 i)).trans o).symm)
      have := MulAction.mem_orbit_of_mem_orbit (⟨_, m⟩ : U i) ((mem_orb U fin).1 h2 i)
      rw [← QuotientGroup.out_eq' (p.2 i)] at this
      rw [Pi.mul_apply, e, one_mul]
      exact this
    · have o := orb_one U (e ▸ (mem_orb U fin).1 h2 i)
      have m : (p.2 i).out ∈ U i := by
        simpa using QuotientGroup.eq.1 (((QuotientGroup.out_eq' (p.2 i)).trans o).symm)
      rw [Pi.mul_apply, e, mul_one, QuotientGroup.mk_mul_of_mem _ m, QuotientGroup.out_eq']
      exact (mem_orb U fin).1 h1 i
  · intro p hp q hq he
    obtain ⟨p1, p2⟩ := Finset.mem_product.1 hp
    obtain ⟨q1, q2⟩ := Finset.mem_product.1 hq
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;> rcases hd i with e | e
    · exact (orb_one U (e ▸ (mem_orb U fin).1 p1 i)).trans (orb_one U (e ▸ (mem_orb U fin).1 q1 i)).symm
    · have hp' : (p.2 i).out ∈ U i := by
        simpa using QuotientGroup.eq.1 (((QuotientGroup.out_eq' (p.2 i)).trans (orb_one U (e ▸ (mem_orb U fin).1 p2 i))).symm)
      have hq' : (q.2 i).out ∈ U i := by
        simpa using QuotientGroup.eq.1 (((QuotientGroup.out_eq' (q.2 i)).trans (orb_one U (e ▸ (mem_orb U fin).1 q2 i))).symm)
      have := congrFun he i
      rw [QuotientGroup.mk_mul_of_mem _ hp', QuotientGroup.mk_mul_of_mem _ hq'] at this
      simpa only [QuotientGroup.out_eq'] using this
    · have e1 := (orb_one U (e ▸ (mem_orb U fin).1 p1 i)).trans (orb_one U (e ▸ (mem_orb U fin).1 q1 i)).symm
      have := congrFun he i
      simp only [e1] at this
      have := congrArg ((q.1 i).out⁻¹ • ·) this
      simpa [MulAction.Quotient.smul_mk] using this
    · exact (orb_one U (e ▸ (mem_orb U fin).1 p2 i)).trans (orb_one U (e ▸ (mem_orb U fin).1 q2 i)).symm
  · intro c hc
    have hc' := (mem_orb U fin).1 hc
    let o : ∀ i, H i ⧸ U i := fun i => ((1 : H i) : H i ⧸ U i)
    have ho : ∀ i, (o i).out ∈ U i := fun i => by
      simpa [o] using QuotientGroup.eq.1 (QuotientGroup.out_eq' (o i)).symm
    refine ⟨(fun i => if h i = 1 then c i else o i,
      fun i => if h i = 1 then o i else (⟨_, ho i⟩ : U i)⁻¹ • c i), ?_, ?_⟩
    · refine Finset.mem_product.2 ⟨(mem_orb U fin).2 fun i => ?_, (mem_orb U fin).2 fun i => ?_⟩
      · by_cases e : h i = 1
        · simp only [if_pos e]
          simpa [e] using hc' i
        · simp only [if_neg e, o, (hd i).resolve_right e]
          exact MulAction.mem_orbit_self _
      · by_cases e : h i = 1
        · simp only [if_pos e, o]
          rw [e]
          exact MulAction.mem_orbit_self _
        · simp only [if_neg e]
          exact MulAction.mem_orbit_of_mem_orbit _ (by simpa [(hd i).resolve_right e] using hc' i)
    · funext i
      by_cases e : h i = 1
      · simp only [if_pos e]
        rw [QuotientGroup.mk_mul_of_mem _ (ho i), QuotientGroup.out_eq']
      · simp only [if_neg e]
        show (o i).out • (((⟨_, ho i⟩ : U i)⁻¹ • c i).out : H i ⧸ U i) = c i
        rw [QuotientGroup.out_eq']
        exact smul_inv_smul (⟨_, ho i⟩ : U i) (c i)
  · intro p _
    rw [← Module.End.mul_apply, ← map_mul]
    exact cls_fix U π hv fun i => (QuotientGroup.out_eq' _).symm

include fin in
theorem gen_all (μ : ι → ℂ) (g : ∀ i, H i) {v : W} (hv : v ∈ productFixedVectors U π)
    (h1 : ∀ i, v ∈ Module.End.maxGenEigenspace (op U π (Pi.mulSingle i (g i))) (μ i)) :
    v ∈ Module.End.maxGenEigenspace (op U π g) (∏ i, μ i) := by
  classical
  let A : (∀ i, H i) → Module.End ℂ (productFixedVectors U π) := fun g => (op U π g).restrict fun _ hx => op_mem U π fin g hx
  have Amul : ∀ {g h : ∀ i, H i}, (∀ i, g i = 1 ∨ h i = 1) → A (g * h) = A g * A h := fun hd =>
    LinearMap.ext fun x => Subtype.ext (op_mul U π fin hd x.2)
  suffices hs : ∀ F : Finset ι, (⟨v, hv⟩ : productFixedVectors U π) ∈
      Module.End.maxGenEigenspace (A fun i => if i ∈ F then g i else 1) (∏ i ∈ F, μ i) by
    have := hs Finset.univ
    simp only [Finset.mem_univ, if_true] at this
    exact (gen_restr _ _ _).1 this
  intro F
  induction F using Finset.induction_on with
  | empty =>
    have e : A (fun _ => 1) = 1 := LinearMap.ext fun x => Subtype.ext (by
      show op U π (fun _ => 1) x.1 = x.1
      rw [op_apply U π fin _ x.2, Finset.sum_eq_single (fun i => ((1 : H i) : H i ⧸ U i))]
      · exact (mem_productFixedVectors U π).1 x.2 _ fun i => by
          simpa using QuotientGroup.eq.1 (QuotientGroup.out_eq' ((1 : H i) : H i ⧸ U i)).symm
      · exact fun c hc hne => absurd (funext fun i => orb_one U ((mem_orb U fin).1 hc i)) hne
      · exact fun hh => absurd ((mem_orb U fin).2 fun i => MulAction.mem_orbit_self _) hh)
    simp only [Finset.notMem_empty, if_false, Finset.prod_empty, e]
    exact (Module.End.mem_maxGenEigenspace _ _ _).2 ⟨1, by simp⟩
  | insert a F ha ih =>
    let gF : ∀ i, H i := fun i => if i ∈ F then g i else 1
    have d1 : ∀ i, Pi.mulSingle a (g a) i = 1 ∨ gF i = 1 := fun i => by
      by_cases e : i = a
      · subst e; exact Or.inr (if_neg ha)
      · exact Or.inl (Pi.mulSingle_eq_of_ne e _)
    have e : (fun i => if i ∈ insert a F then g i else 1) = Pi.mulSingle a (g a) * gF := funext fun i => by
      by_cases e : i = a
      · subst e; simp [gF, ha]
      · simp [gF, e]
    have e' : Pi.mulSingle a (g a) * gF = gF * Pi.mulSingle a (g a) := funext fun i => by
      rcases d1 i with e | e <;> simp [e]
    have hc : Commute (A (Pi.mulSingle a (g a))) (A gF) := by
      rw [Commute, SemiconjBy, ← Amul d1, ← Amul (fun i => (d1 i).symm), e']
    rw [Finset.prod_insert ha, e, Amul d1]
    exact gen_mul hc ((gen_restr _ _ _).2 (h1 a)) ih

end prod

end ArtinAllFieldsLemmas.JO3_d11_ClassLine
