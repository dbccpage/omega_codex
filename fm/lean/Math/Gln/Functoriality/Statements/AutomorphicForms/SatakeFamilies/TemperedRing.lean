import Gln.Functoriality.Statements.AutomorphicForms.Cuspidality.LocalIdentities
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical
noncomputable section
namespace TransferCuspidality.GermDifferenceExtension
def cnt (S : Multiset ℂ) : ℂ →₀ ℤ := (S.map fun A => Finsupp.single A (1 : ℤ)).sum
theorem cnt_apply (S : Multiset ℂ) (A : ℂ) : cnt S A = S.count A := by
  induction S using Multiset.induction_on with
  | empty => simp [cnt]
  | cons a s ih =>
    unfold cnt at *
    rw [Multiset.map_cons, Multiset.sum_cons, Finsupp.add_apply, ih, Multiset.count_cons, Finsupp.single_apply]
    by_cases h : a = A
    · simp [h, add_comm]
    · simp [h, Ne.symm h]
theorem cnt_inj {S T : Multiset ℂ} (h : cnt S = cnt T) : S = T := by
  ext A
  have := congrArg (· A) h
  simpa [cnt_apply] using this
abbrev M := MonoidAlgebra ℤ ℂ
def kap (U : Multiset ℂ) : M := (U.map fun g => MonoidAlgebra.single g (1 : ℤ)).sum
theorem kap_coeff (U : Multiset ℂ) : (kap U).coeff = cnt U := by
  induction U using Multiset.induction_on with
  | empty => simp [kap, cnt]
  | cons a s ih =>
    unfold kap cnt at *
    simp only [Multiset.map_cons, Multiset.sum_cons, MonoidAlgebra.coeff_add, ih, MonoidAlgebra.coeff_single]
theorem kap_inj {U V : Multiset ℂ} (h : kap U = kap V) : U = V := cnt_inj (by rw [← kap_coeff, ← kap_coeff, h])
theorem kap_add (U V : Multiset ℂ) : kap (U + V) = kap U + kap V := by simp [kap]
theorem kap_mul (s t : Multiset ℂ) : kap (pairs (· * ·) s t) = kap s * kap t := by
  induction s using Multiset.induction_on with
  | empty => simp [kap, pairs]
  | cons a s ih =>
    unfold pairs kap at *
    simp only [Multiset.map_cons, Multiset.sum_cons, add_mul, ← ih, Multiset.cons_bind, Multiset.map_add, Multiset.sum_add]
    simp only [Multiset.map_map, Function.comp_def, ← Multiset.sum_map_mul_left, MonoidAlgebra.single_mul_single, mul_one]
def th0 : M →+* M := MonoidAlgebra.mapDomainRingHom ℤ (invMonoidHom : ℂ →* ℂ)
theorem kap_inv (s : Multiset ℂ) : th0 (kap s) = kap (s.map (·⁻¹)) := by
  simp [kap, map_multiset_sum, th0]
def th {ι : Type} (l : Filter ι) : Germ l M →+* Germ l M where
  toFun := Germ.map th0
  map_one' := by rw [← Germ.coe_one, Germ.map_coe]; congr 1; funext v; simp
  map_zero' := by rw [← Germ.coe_zero, Germ.map_coe]; congr 1
  map_mul' x y := Germ.inductionOn₂ x y fun f g => by
    rw [← Germ.coe_mul, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_mul]; congr 1; funext v; simp
  map_add' x y := Germ.inductionOn₂ x y fun f g => by
    rw [← Germ.coe_add, Germ.map_coe, Germ.map_coe, Germ.map_coe, ← Germ.coe_add]; congr 1; funext v; simp
variable {F : Type} [Field F] [NumberField F]
def Γ (f : Fam F) : Germ (cofinite : Filter (Pl F)) M := ((fun v => kap (f v) : Pl F → M) : Germ cofinite M)
theorem Γ_iff (f g : Fam F) : Γ f = Γ g ↔ Iso f g :=
  ⟨fun h => (Germ.coe_eq.1 h).mono fun _ e => kap_inj e, fun h => Germ.coe_eq.2 (h.mono fun v e => by simp only [e])⟩
theorem Γ_add (f g : Fam F) : Γ (f + g) = Γ f + Γ g := by
  unfold Γ; rw [← Germ.coe_add]; congr 1; funext v; simp [kap_add]
theorem Γ_zero : Γ (0 : Fam F) = 0 := by
  unfold Γ; rw [← Germ.coe_zero]; congr 1
theorem Γ_one : Γ (triv : Fam F) = 1 := by
  unfold Γ; rw [← Germ.coe_one]; congr 1; funext v; simp [kap, triv, MonoidAlgebra.one_def]
theorem Γ_mul (f g : Fam F) : Γ (tensorSatake f g) = Γ f * Γ g := by
  unfold Γ; rw [← Germ.coe_mul]; congr 1; funext v; exact kap_mul _ _
theorem Γ_inv (f : Fam F) : th cofinite (Γ f) = Γ (dual f) := by
  show Germ.map th0 (Γ f) = _
  unfold Γ; rw [Germ.map_coe]; congr 1; funext v; exact kap_inv _
structure ClosedUnderOperations (T : Fam F → Prop) : Prop where
  zero : T 0
  one : T triv
  add : ∀ a b, T a → T b → T (a + b)
  mul : ∀ a b, T a → T b → T (tensorSatake a b)
  du : ∀ a, T a → T (dual a)
def sub {T : Fam F → Prop} (h : ClosedUnderOperations T) : Subring (Germ (cofinite : Filter (Pl F)) M) where
  carrier := {x | ∃ a b, T a ∧ T b ∧ x = Γ a - Γ b}
  zero_mem' := ⟨0, 0, h.zero, h.zero, by simp⟩
  one_mem' := ⟨triv, 0, h.one, h.zero, by simp [Γ_zero, Γ_one]⟩
  add_mem' := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨a + c, b + d, h.add _ _ ha hc, h.add _ _ hb hd, by simp only [Γ_add]; ring⟩
  neg_mem' := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨b, a, hb, ha, by ring⟩
  mul_mem' := by
    rintro _ _ ⟨a, b, ha, hb, rfl⟩ ⟨c, d, hc, hd, rfl⟩
    exact ⟨tensorSatake a c + tensorSatake b d, tensorSatake a d + tensorSatake b c, h.add _ _ (h.mul _ _ ha hc) (h.mul _ _ hb hd),
      h.add _ _ (h.mul _ _ ha hd) (h.mul _ _ hb hc), by simp only [Γ_add, Γ_mul]; ring⟩
structure Pre (T : Fam F → Prop) {R : Type} [CommRing R] (θ : R →+* R) (g : Fam F → R) : Prop where
  inj : ∀ a b, T a → T b → (g a = g b ↔ Iso a b)
  add : ∀ a b, T a → T b → g (a + b) = g a + g b
  mul : ∀ a b, T a → T b → g (tensorSatake a b) = g a * g b
  du : ∀ a, T a → g (dual a) = θ (g a)
  one : g triv = 1
  zero : g 0 = 0
  surj : ∀ x, ∃ a b, T a ∧ T b ∧ x = g a - g b
theorem pre {T : Fam F → Prop} (h : ClosedUnderOperations T) : ∃ (R : Type) (_ : CommRing R) (θ : R →+* R) (g : Fam F → R), Pre T θ g := by
  have hm : ∀ a, T a → Γ a ∈ sub h := fun a ha => ⟨a, 0, ha, h.zero, by simp [Γ_zero]⟩
  have ht : ∀ x ∈ sub h, th cofinite x ∈ sub h := by
    rintro _ ⟨a, b, ha, hb, rfl⟩
    exact ⟨dual a, dual b, h.du _ ha, h.du _ hb, by rw [map_sub, Γ_inv, Γ_inv]⟩
  let g : Fam F → sub h := fun a => if ha : T a then ⟨Γ a, hm a ha⟩ else 0
  have hg : ∀ a, T a → (g a).1 = Γ a := fun a ha => by simp [g, ha]
  refine ⟨sub h, inferInstance, (th cofinite).restrict (sub h) (sub h) ht, g, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b ha hb
    rw [Subtype.ext_iff, hg a ha, hg b hb, Γ_iff]
  · intro a b ha hb
    apply Subtype.ext
    rw [Subring.coe_add, hg a ha, hg b hb, hg _ (h.add _ _ ha hb), Γ_add]
  · intro a b ha hb
    apply Subtype.ext
    rw [Subring.coe_mul, hg a ha, hg b hb, hg _ (h.mul _ _ ha hb), Γ_mul]
  · intro a ha
    apply Subtype.ext
    rw [hg _ (h.du _ ha), RingHom.coe_restrict_apply, hg a ha, Γ_inv]
  · apply Subtype.ext
    rw [hg _ h.one, Γ_one]; rfl
  · apply Subtype.ext
    rw [hg _ h.zero, Γ_zero]; rfl
  · rintro ⟨_, a, b, ha, hb, rfl⟩
    refine ⟨a, b, ha, hb, Subtype.ext ?_⟩
    rw [AddSubgroupClass.coe_sub, hg a ha, hg b hb]
variable {T : Fam F → Prop} {R : Type} [CommRing R] {θ : R →+* R} {g : Fam F → R}
theorem extend (h : ClosedUnderOperations T) (p : Pre T θ g) {B : Type} [AddCommGroup B] (k : Fam F → B)
    (ka : ∀ a b, T a → T b → k (a + b) = k a + k b) (ki : ∀ a b, T a → T b → Iso a b → k a = k b) :
    ∃ φ : R →+ B, ∀ a, T a → φ (g a) = k a := by
  have key : ∀ a b c d, T a → T b → T c → T d → g a - g b = g c - g d → k a - k b = k c - k d := by
    intro a b c d ha hb hc hd e
    rw [sub_eq_sub_iff_add_eq_add] at e ⊢
    rw [← p.add _ _ ha hd, ← p.add _ _ hc hb, p.inj _ _ (h.add _ _ ha hd) (h.add _ _ hc hb)] at e
    rw [← ka _ _ ha hd, ← ka _ _ hc hb]
    exact ki _ _ (h.add _ _ ha hd) (h.add _ _ hc hb) e
  choose u w hu hw e using p.surj
  have k0 : k 0 = 0 := by
    have := ka 0 0 h.zero h.zero
    simpa using this
  refine ⟨AddMonoidHom.mk' (fun x => k (u x) - k (w x)) fun x y => ?_, fun a ha => ?_⟩
  · have := key (u (x + y)) (w (x + y)) (u x + u y) (w x + w y) (hu _) (hw _) (h.add _ _ (hu _) (hu _))
      (h.add _ _ (hw _) (hw _)) (by
        rw [← e, p.add _ _ (hu _) (hu _), p.add _ _ (hw _) (hw _), add_sub_add_comm, ← e, ← e])
    rw [this, ka _ _ (hu _) (hu _), ka _ _ (hw _) (hw _), add_sub_add_comm]
  · have := key (u (g a)) (w (g a)) a 0 (hu _) (hw _) ha h.zero (by rw [← e, p.zero, sub_zero])
    rw [k0, sub_zero] at this
    exact this
theorem uniq (p : Pre T θ g) {B : Type} [AddCommGroup B] (φ ψ : R →+ B) (e : ∀ a, T a → φ (g a) = ψ (g a)) : φ = ψ := by
  ext x
  obtain ⟨a, b, ha, hb, rfl⟩ := p.surj x
  rw [map_sub, map_sub, e a ha, e b hb]
end TransferCuspidality.GermDifferenceExtension
end
end
section
open NumberField IsDedekindDomain Filter RamanujanSelberg CyclicBaseChange
open scoped Classical
noncomputable section
namespace TransferCuspidality.TemperedGermRing
open GermDifferenceExtension
variable {F : Type} [Field F] [NumberField F]
theorem triv_isCuspidalFamily (K : CuspidalityInputs) : IsCuspidalFamily (triv : Fam F) := (K.ops F).1
theorem tempered_trivial : IsTemperedFamily₂ (triv : Fam F) := Eventually.of_forall fun v z hz => by
  simp only [triv, Multiset.mem_singleton] at hz; simp [hz]
theorem tempered_zero : IsTemperedFamily₂ (0 : Fam F) := Eventually.of_forall fun v z hz => by simp at hz
theorem clo (K : CuspidalityInputs) (h : TransfersOverField F) : ClosedUnderOperations (IsTemperedAutomorphic : Fam F → Prop) where
  zero := ⟨(K.dec F).zero, tempered_zero⟩
  one := ⟨(K.dec F).ofCusp _ (triv_isCuspidalFamily K), tempered_trivial⟩
  add a b ha hb := ⟨(K.dec F).add _ _ ha.1 hb.1, ((K.l0 F).tempered_add_iff _ _).2 ⟨ha.2, hb.2⟩⟩
  mul a b ha hb := ((K.tena F h).2.1 a b ha hb).1
  du a ha := ⟨(K.dec F).dualA _ ha.1, (K.l0 F).tempered_dual _ ha.2⟩
variable {R : Type} [CommRing R] {θ : R →+* R} {g : Fam F → R}
def bas (g : Fam F → R) : Set R := {x | ∃ a, IsCuspidalFamily a ∧ IsTemperedFamily₂ a ∧ g a = x}
theorem list_sum_mem_closure_basis (K : CuspidalityInputs) (h : TransfersOverField F) (p : Pre IsTemperedAutomorphic θ g) (l : List (Fam F)) (hl : ∀ d ∈ l, IsCuspidalFamily d) (ht : IsTemperedFamily₂ l.sum) :
    IsTemperedAutomorphic l.sum ∧ g l.sum ∈ AddSubmonoid.closure (bas g) := by
  induction l with
  | nil => exact ⟨(clo K h).zero, by simp [p.zero]⟩
  | cons d l ih =>
    rw [List.sum_cons] at ht ⊢
    obtain ⟨t1, t2⟩ := ((K.l0 F).tempered_add_iff _ _).1 ht
    have hd := hl d (by simp)
    obtain ⟨i1, i2⟩ := ih (fun e he => hl e (by simp [he])) t2
    have td : IsTemperedAutomorphic d := ⟨(K.dec F).ofCusp _ hd, t1⟩
    refine ⟨(clo K h).add _ _ td i1, ?_⟩
    rw [p.add _ _ td i1]
    exact add_mem (AddSubmonoid.subset_closure ⟨d, hd, t1, rfl⟩) i2
theorem mem_closure_basis_iff (K : CuspidalityInputs) (h : TransfersOverField F) (p : Pre IsTemperedAutomorphic θ g) (x : R) :
    x ∈ AddSubmonoid.closure (bas g) ↔ ∃ a, IsTemperedAutomorphic a ∧ g a = x := by
  constructor
  · intro hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨a, ha, ht, e⟩ := hx
      exact ⟨a, ⟨(K.dec F).ofCusp _ ha, ht⟩, e⟩
    | zero => exact ⟨0, (clo K h).zero, p.zero⟩
    | add x y _ _ ix iy =>
      obtain ⟨a, ha, rfl⟩ := ix
      obtain ⟨b, hb, rfl⟩ := iy
      exact ⟨a + b, (clo K h).add _ _ ha hb, p.add _ _ ha hb⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨l, hl, e⟩ := (K.dec F).list a ha.1
    obtain ⟨i1, i2⟩ := list_sum_mem_closure_basis K h p l hl ((K.l0 F).tempered_of_iso₃ _ _ e ha.2)
    rwa [(p.inj _ _ ha i1).2 e]
theorem exRk (K : CuspidalityInputs) (h : TransfersOverField F) (p : Pre IsTemperedAutomorphic θ g) :
    ∃ rk : R →+* ℤ, ∀ a (n : ℕ), IsTemperedAutomorphic a → Rank a n → rk (g a) = n := by
  have D := K.dec F
  have L := K.l0 F
  have c := clo K h
  let k : Fam F → ℤ := fun a => if ha : ∃ n, Rank a n then (ha.choose : ℕ) else 0
  have hk : ∀ a n, Rank a n → k a = n := fun a n hn => by
    have ha : ∃ n, Rank a n := ⟨n, hn⟩
    simp only [k, dif_pos ha]
    rw [D.rankU a _ _ ha.choose_spec hn]
  obtain ⟨φ, hφ⟩ := extend c p k (fun a b ha hb => by
      obtain ⟨n, hn⟩ := D.rankA a ha.1
      obtain ⟨m, hm⟩ := D.rankA b hb.1
      rw [hk _ _ hn, hk _ _ hm, hk _ _ (L.rankAdd _ _ _ _ hn hm)]; simp)
    (fun a b ha _ e => by
      obtain ⟨n, hn⟩ := D.rankA a ha.1
      rw [hk _ _ hn, hk _ _ (L.rankI _ _ _ e hn)])
  have hm : ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → φ (g a * g b) = φ (g a) * φ (g b) := fun a b ha hb => by
    obtain ⟨n, hn⟩ := D.rankA a ha.1
    obtain ⟨m, hm⟩ := D.rankA b hb.1
    rw [← p.mul _ _ ha hb, hφ _ ha, hφ _ hb, hφ _ (c.mul _ _ ha hb), hk _ _ hn, hk _ _ hm,
      hk _ _ (L.rank_tensorSatake _ _ _ _ hn hm)]; simp
  refine ⟨{ φ with map_one' := ?_, map_mul' := fun x y => ?_ }, fun a n ha hn => ?_⟩
  · show φ 1 = 1
    rw [← p.one, hφ _ c.one, hk _ 1 (L.sing1 ▸ L.rankS _)]; simp
  · show φ (x * y) = φ x * φ y
    obtain ⟨a, b, ha, hb, rfl⟩ := p.surj x
    obtain ⟨a', b', ha', hb', rfl⟩ := p.surj y
    simp only [sub_mul, mul_sub, map_sub, hm, ha, hb, ha', hb']
  · show φ (g a) = n
    rw [hφ _ ha, hk _ _ hn]
theorem exists_bilinear_extending_iprod (K : CuspidalityInputs) (h : TransfersOverField F) (p : Pre IsTemperedAutomorphic θ g) :
    ∃ ip : R →+ R →+ ℤ, ∀ a b, IsTemperedAutomorphic a → IsTemperedAutomorphic b → ip (g a) (g b) = homPoleOrder a b := by
  have P := K.pr F
  have L := K.l0 F
  have c := clo K h
  have h1 : ∀ a : Fam F, ∃ φ : R →+ ℤ, IsTemperedAutomorphic a → ∀ b, IsTemperedAutomorphic b → φ (g b) = homPoleOrder a b := fun a => by
    by_cases ha : IsTemperedAutomorphic a
    · obtain ⟨φ, hφ⟩ := extend c p (fun b => (homPoleOrder a b : ℤ))
        (fun b b' hb hb' => by rw [P.addR _ _ _ ha.1 hb.1 hb'.1]; simp)
        (fun b b' _ _ e => by rw [P.iso _ _ _ _ (L.refl a) e])
      exact ⟨φ, fun _ => hφ⟩
    · exact ⟨0, fun h => absurd h ha⟩
  choose k hk using h1
  obtain ⟨φ, hφ⟩ := extend c p k
    (fun a a' ha ha' => uniq p _ _ fun b hb => by
      rw [AddMonoidHom.add_apply, hk _ ha _ hb, hk _ ha' _ hb, hk _ (c.add _ _ ha ha') _ hb, P.addL _ _ _ ha.1 ha'.1 hb.1]
      simp)
    (fun a a' ha ha' e => uniq p _ _ fun b hb => by
      rw [hk _ ha _ hb, hk _ ha' _ hb, P.iso _ _ _ _ e (L.refl b)])
  exact ⟨φ, fun a b ha hb => by rw [hφ _ ha, hk _ ha _ hb]⟩
theorem germ_sing_pow (K : CuspidalityInputs) (p : Pre IsTemperedAutomorphic θ g) (c : Pl F → ℂ) (hc : IsUnitaryHeckeCharacter₂ c) (n : ℕ) :
    g (sing (c ^ n)) = g (sing c) ^ n := by
  have D := K.dec F
  have L := K.l0 F
  have ts : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → IsTemperedAutomorphic (sing c) := fun c hc => ⟨D.ofCusp _ hc, (D.chr c hc).1⟩
  induction n with
  | zero => rw [pow_zero, pow_zero, ← p.one]; rfl
  | succ n ih => rw [pow_succ, pow_succ, ← ih, ← L.singM, p.mul _ _ (ts _ ((D.chr c hc).2.2.2 n)) (ts _ hc)]
theorem model (K : CuspidalityInputs) (h : TransfersOverField F) (p : Pre IsTemperedAutomorphic θ g) : Nonempty (Model F R) := by
  have D := K.dec F
  have P := K.pr F
  have L := K.l0 F
  have c := clo K h
  obtain ⟨rk, hrk⟩ := exRk K h p
  obtain ⟨ip, hip⟩ := exists_bilinear_extending_iprod K h p
  have ts : ∀ c : Pl F → ℂ, IsUnitaryHeckeCharacter₂ c → IsTemperedAutomorphic (sing c) := fun c hc => ⟨D.ofCusp _ hc, (D.chr c hc).1⟩
  let B : Based R := {
    C := bas g
    θ := θ
    rk := rk
    ip := ip
    span := by
      have hs : ∀ a, IsTemperedAutomorphic a → g a ∈ AddSubgroup.closure (bas g) := fun a ha =>
        AddSubgroup.le_closure_toAddSubmonoid _ ((mem_closure_basis_iff K h p _).2 ⟨a, ha, rfl⟩)
      refine eq_top_iff.2 fun x _ => ?_
      obtain ⟨a, b, ha, hb, rfl⟩ := p.surj x
      exact sub_mem (hs a ha) (hs b hb)
    one := ⟨triv, triv_isCuspidalFamily K, tempered_trivial, p.one⟩
    dual := by
      rintro _ ⟨a, ha, ht, rfl⟩
      have ta : IsTemperedAutomorphic a := ⟨D.ofCusp _ ha, ht⟩
      obtain ⟨n, n0, hn⟩ := D.rankC a ha
      refine ⟨⟨dual a, ((K.ops F).2.2 a ha).1, L.tempered_dual _ ht, p.du _ ta⟩, ?_, ?_, ?_⟩
      · rw [← p.du _ ta, ← p.du _ (c.du _ ta), L.dualD]
      · rw [← p.du _ ta, hrk _ _ ta hn, hrk _ _ (c.du _ ta) (L.rankDual _ _ hn)]
      · rw [hrk _ _ ta hn]; exact_mod_cast n0
    mul := by
      rintro _ ⟨a, ha, ht, rfl⟩ _ ⟨b, hb, hu, rfl⟩
      have ta : IsTemperedAutomorphic a := ⟨D.ofCusp _ ha, ht⟩
      have tb : IsTemperedAutomorphic b := ⟨D.ofCusp _ hb, hu⟩
      exact (mem_closure_basis_iff K h p _).2 ⟨tensorSatake a b, c.mul _ _ ta tb, p.mul _ _ ta tb⟩
    orth := by
      rintro _ ⟨a, ha, ht, rfl⟩ _ ⟨b, hb, hu, rfl⟩
      have ta : IsTemperedAutomorphic a := ⟨D.ofCusp _ ha, ht⟩
      have tb : IsTemperedAutomorphic b := ⟨D.ofCusp _ hb, hu⟩
      rw [hip _ _ ta tb, P.cusp _ _ ha hb]
      by_cases e : Iso a b
      · rw [if_pos e, if_pos ((p.inj _ _ ta tb).2 e)]; simp
      · rw [if_neg e, if_neg fun e' => e ((p.inj _ _ ta tb).1 e')]; simp
    adj := by
      have key : ∀ a b d, IsTemperedAutomorphic a → IsTemperedAutomorphic b → IsTemperedAutomorphic d → ip (g a * g b) (g d) = ip (g a) (g d * θ (g b)) := by
        intro a b d ha hb hd
        rw [← p.mul _ _ ha hb, ← p.du _ hb, ← p.mul _ _ hd (c.du _ hb), hip _ _ (c.mul _ _ ha hb) hd,
          hip _ _ ha (c.mul _ _ hd (c.du _ hb))]
        congr 1
        apply P.congr
        rw [L.homE, L.homE, L.dualT, L.dualD, L.assoc, L.comm b]
        exact L.refl _
      intro x y z
      obtain ⟨a, b, ha, hb, rfl⟩ := p.surj x
      obtain ⟨a', b', ha', hb', rfl⟩ := p.surj y
      obtain ⟨a'', b'', ha'', hb'', rfl⟩ := p.surj z
      simp only [sub_mul, mul_sub, map_sub, AddMonoidHom.sub_apply, key, ha, hb, ha', hb', ha'', hb'']
      ring
    tw := by
      rintro _ ⟨a, ha, ht, rfl⟩ _ ⟨b, hb, hu, rfl⟩ r1 e
      have ta : IsTemperedAutomorphic a := ⟨D.ofCusp _ ha, ht⟩
      have tb : IsTemperedAutomorphic b := ⟨D.ofCusp _ hb, hu⟩
      obtain ⟨n, -, hn⟩ := D.rankC a ha
      obtain ⟨m, -, hm⟩ := D.rankC b hb
      rw [hrk _ _ ta hn] at r1
      obtain rfl : n = 1 := by exact_mod_cast r1
      obtain ⟨χ, hχ, i⟩ := D.rank1 a ta.1 hn
      rw [(p.inj _ _ ta (ts _ hχ)).2 i] at e ⊢
      rw [← p.mul _ _ (ts _ hχ) tb, p.inj _ _ (c.mul _ _ (ts _ hχ) tb) tb, ← L.twE] at e
      have := D.stw b χ m tb.1 hm e
      rw [hrk _ _ tb hm, Int.toNat_natCast, ← germ_sing_pow K p χ hχ, ← p.one,
        p.inj _ _ (ts _ ((D.chr χ hχ).2.2.2 m)) c.one]
      exact this.mono fun v hv => by simp [sing, triv, hv] }
  exact ⟨⟨B, g, p.inj, p.add, p.mul, p.du, p.one, fun _ => Iff.rfl, mem_closure_basis_iff K h p, hrk, hip⟩⟩
end TransferCuspidality.TemperedGermRing
theorem TransferCuspidality.based_ring_model_of_hypotheses : TransferCuspidality.CuspidalityInputs → TransferCuspidality.MOD := fun K F _ _ h => by
  obtain ⟨R, i, θ, g, p⟩ := TransferCuspidality.GermDifferenceExtension.pre (TransferCuspidality.TemperedGermRing.clo K h)
  exact ⟨R, i, TransferCuspidality.TemperedGermRing.model K h p⟩
end
end
