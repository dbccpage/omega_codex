import Mathlib
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.CharacterSums
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurGL2.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.Statement
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurPrimeRank.HilbertIrreducibility
import Gln.Functoriality.SmallRank.GaloisRepresentations.FontaineMazurCompatibleSystems.Hypotheses
import Gln.Functoriality.SmallRank.Curves.MoretBailly.TotallyRealField
import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingRings.FontaineLaffailleStatements
import Gln.Functoriality.SmallRank.EllipticCurves.TotallyRealModularity.TwistAndSplitting
import Gln.Functoriality.SmallRank.GaloisRepresentations.DworkMonodromy.DecompositionAndGeometricGroups
import Gln.Functoriality.SmallRank.Statements.FontaineMazur.AnyResidueField
import Gln.AlgebraicGeometry.CurvesAndAbelianSchemes.Theorems.Valuations.ValuationExtensions.ResidueFieldAlgebraicallyClosed
section
set_option linter.unusedSectionVars false
open Polynomial
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.k
variable {k : Type} [Field k]
theorem mul_mem_of_pow_eq_self_of_sq_stable {p f N : ℕ} [CharP k p] (hp : p.Prime) {ζ : k} (hz : IsPrimitiveRoot ζ N) (hodd : Odd N)
    (ho : orderOf (p : ZMod N) = f) (T : AddSubgroup k) (hT : (T : Set k).Finite) {b : k} (hb : b ∈ T) (b0 : b ≠ 0)
    (hs : ∀ t ∈ T, ζ ^ 2 * t ∈ T) {r : k} (hr : r ^ p ^ f = r) : r * b ∈ T := by
  let A : Subfield k :=
    { carrier := {r | ∀ t ∈ T, r * t ∈ T}
      mul_mem' := fun h h' t ht => by rw [mul_assoc]; exact h _ (h' t ht)
      one_mem' := fun t ht => by rwa [one_mul]
      add_mem' := fun h h' t ht => by rw [add_mul]; exact add_mem (h t ht) (h' t ht)
      zero_mem' := fun t _ => by rw [zero_mul]; exact zero_mem _
      neg_mem' := fun h t ht => by rw [neg_mul]; exact neg_mem (h t ht)
      inv_mem' := fun r h t ht => by
        by_cases r0 : r = 0
        · simp [r0]
        obtain ⟨s, hs, rfl⟩ := ((hT.injOn_iff_bijOn_of_mapsTo (f := fun t => r * t) h).1
          (mul_right_injective₀ r0).injOn).surjOn ht
        simpa [r0] using hs }
  have : Finite T := hT
  have : Finite A := Finite.of_injective (fun r : A => (⟨r.1 * b, r.2 b hb⟩ : T)) fun r s e =>
    Subtype.ext (mul_right_cancel₀ b0 (congrArg Subtype.val e))
  have := Fintype.ofFinite A
  have := Fact.mk hp
  obtain ⟨n, -, hn⟩ := FiniteField.card A p
  have hA : ∀ a ∈ A, a ^ p ^ (n : ℕ) = a := fun a ha => by
    rw [← hn]; exact congrArg Subtype.val (FiniteField.pow_card (⟨a, ha⟩ : A))
  obtain ⟨m, hm⟩ := hodd
  have z0 : ζ ≠ 0 := hz.ne_zero (by omega)
  have zA : ζ ∈ A := by
    have := pow_mem (show ζ ^ 2 ∈ A from hs) (m + 1)
    rwa [← pow_mul, show 2 * (m + 1) = N + 1 by omega, pow_succ, hz.pow_eq_one, one_mul] at this
  have pp : 0 < p ^ (n : ℕ) := pow_pos hp.pos _
  have d1 : N ∣ p ^ (n : ℕ) - 1 := hz.dvd_of_pow_eq_one _ (mul_right_cancel₀ z0 (by
    rw [← pow_succ, Nat.sub_add_cancel pp, one_mul, hA ζ zA]))
  have d2 : f ∣ n := by
    rw [← ho, orderOf_dvd_iff_pow_eq_one]
    have := (ZMod.natCast_eq_zero_iff _ _).2 d1
    rw [Nat.cast_sub pp] at this
    push_cast at this; exact sub_eq_zero.1 this
  have hr2 : r ^ p ^ (n : ℕ) = r := by
    obtain ⟨c, hc⟩ := d2
    rw [hc]; clear hc
    induction c with
    | zero => simp
    | succ c ih => rw [mul_add, mul_one, pow_add, pow_mul, ih, hr]
  by_contra hc
  have rA : r ∉ A := fun h => hc (h b hb)
  have h1 : 1 < p ^ (n : ℕ) := hn ▸ Fintype.one_lt_card
  have hsub : insert r (Finset.univ.image fun a : A => a.1) ⊆ (X ^ p ^ (n : ℕ) - X : k[X]).roots.toFinset := fun z hz => by
    rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero k h1)]
    simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at hz
    rcases hz with rfl | ⟨a, rfl⟩
    · simp [hr2]
    · simp [hA a.1 a.2]
  have c1 := (Finset.card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans (card_roots' _))
  rw [FiniteField.X_pow_card_sub_X_natDegree_eq k h1, Finset.card_insert_of_notMem (by simpa using rA),
    Finset.card_image_of_injective _ Subtype.val_injective, Finset.card_univ, hn] at c1
  omega
structure Rl (R : k → k → k → k → Prop) (F : Subfield k) (ζ : k) : Prop where
  mul : ∀ {a b c d a' b' c' d'}, R a b c d → R a' b' c' d' → R (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d')
  inv : ∀ {a b c d}, R a b c d → R d (-b) (-c) a
  det : ∀ {a b c d}, R a b c d → a * d - b * c = 1
  tr : ∀ {a b c d}, R a b c d → a + d ∈ F
  x : R ζ 0 0 ζ⁻¹
  fin : ∃ S : Set k, S.Finite ∧ ∀ {a b c d}, R a b c d → b ∈ S ∧ c ∈ S
variable {R : k → k → k → k → Prop} {F : Subfield k} {ζ : k}
theorem Rl.swap (h : Rl R F ζ) : Rl (fun a b c d => R d c b a) F ζ where
  mul h1 h2 := by convert h.mul h1 h2 using 1 <;> ring
  inv h1 := h.inv h1
  det h1 := by rw [← h.det h1]; ring
  tr h1 := by rw [add_comm]; exact h.tr h1
  x := by simpa using h.inv h.x
  fin := h.fin.imp fun _ hS => ⟨hS.1, fun h1 => (hS.2 h1).symm⟩
theorem Rl.scale (h : Rl R F ζ) {β : k} (h0 : β ≠ 0) : Rl (fun a b c d => R a (β * b) (c / β) d) F ζ where
  mul h1 h2 := by convert h.mul h1 h2 using 1 <;> field_simp
  inv h1 := by convert h.inv h1 using 1 <;> ring
  det h1 := by rw [← h.det h1]; field_simp
  tr h1 := h.tr h1
  x := by simpa using h.x
  fin := by
    obtain ⟨S, hS, h1⟩ := h.fin
    refine ⟨(fun t => t / β) '' S ∪ (fun t => t * β) '' S, (hS.image _).union (hS.image _), fun h2 => ?_⟩
    exact ⟨Or.inl ⟨_, (h1 h2).1, by field_simp⟩, Or.inr ⟨_, (h1 h2).2, by field_simp⟩⟩
theorem Rl.z0 (h : Rl R F ζ) : ζ ≠ 0 := fun e => by simpa [e] using h.det h.x
theorem Rl.one (h : Rl R F ζ) : R 1 0 0 1 := by simpa [h.z0] using h.mul h.x (h.inv h.x)
theorem Rl.diag (h : Rl R F ζ) (hF : ζ ∈ F) (h2 : ζ ^ 2 ≠ 1) {a b c d : k} (h1 : R a b c d) : a ∈ F ∧ d ∈ F := by
  have t1 := h.tr h1
  have t2 := h.tr (h.mul h.x h1)
  have z0 := h.z0
  have h3 : ζ ^ 2 - 1 ≠ 0 := sub_ne_zero.2 h2
  have ha : a ∈ F := by
    convert div_mem (sub_mem (mul_mem hF t2) t1) (sub_mem (pow_mem hF 2) (one_mem F)) using 1
    field_simp; ring
  exact ⟨ha, by simpa using sub_mem t1 ha⟩
theorem Rl.unip (h : Rl R F ζ) (h2 : ζ ^ 2 ≠ 1) {a b d : k} (h1 : R a b 0 d) (b0 : b ≠ 0) : ∃ t, t ≠ 0 ∧ R 1 t 0 1 := by
  have z0 := h.z0
  have e : a * d = 1 := by simpa using h.det h1
  have a0 : a ≠ 0 := left_ne_zero_of_mul_eq_one e
  refine ⟨a * b * (ζ ^ 2 - 1), mul_ne_zero (mul_ne_zero a0 b0) (sub_ne_zero.2 h2), ?_⟩
  convert h.mul (h.mul (h.mul h.x h1) (h.inv h.x)) (h.inv h1) using 1 <;> field_simp <;> grind
theorem Rl.all (h : Rl R F ζ) (hF : ζ ∈ F) (h2 : ζ ^ 2 ≠ 1) (hU : ∀ t ∈ F, R 1 t 0 1) {a b c d : k} (h1 : R a b c d)
    (c0 : c ≠ 0) {a' b' c' d' : k} (ha : a' ∈ F) (hb : b' ∈ F) (hc : c' ∈ F) (hd : d' ∈ F) (e : a' * d' - b' * c' = 1) :
    R a' b' c' d' := by
  obtain ⟨aF, dF⟩ := h.diag hF h2 h1
  have cF : c ∈ F := by simpa using sub_mem (h.diag hF h2 (h.mul (hU 1 (one_mem F)) h1)).1 aF
  have e1 := h.det h1
  have w : R 0 (-c⁻¹) c 0 := by
    convert h.mul (h.mul (hU _ (neg_mem (div_mem aF cF))) h1) (hU _ (neg_mem (div_mem dF cF))) using 1 <;> field_simp <;> grind
  have hL : ∀ t ∈ F, R 1 0 t 1 := fun t ht => by
    convert h.mul (h.mul w (hU _ (neg_mem (div_mem ht (pow_mem cF 2))))) (h.inv w) using 1 <;> field_simp <;> ring
  have key : ∀ a' b' c' d' : k, a' ∈ F → c' ∈ F → d' ∈ F → a' * d' - b' * c' = 1 → c' ≠ 0 → R a' b' c' d' := by
    intro a' b' c' d' ha hc hd e c0
    convert h.mul (h.mul (hU _ (div_mem (sub_mem ha (one_mem F)) hc)) (hL _ hc)) (hU _ (div_mem (sub_mem hd (one_mem F)) hc))
      using 1 <;> field_simp <;> grind
  by_cases c0 : c' = 0
  · subst c0
    have a0 : a' ≠ 0 := fun e0 => by simp [e0] at e
    have := h.mul (hL _ (neg_mem (one_mem F))) (key a' b' a' (b' + d') ha ha (add_mem hb hd) (by grind) a0)
    convert this using 1 <;> ring
  · exact key _ _ _ _ ha hc hd e c0
theorem Rl.caseA {p f N : ℕ} [CharP k p] (hp : p.Prime) (hz : IsPrimitiveRoot ζ N) (hodd : Odd N) (hN : 7 ≤ N)
    (ho : orderOf (p : ZMod N) = f) (hF : ∀ r, r ∈ F ↔ r ^ p ^ f = r) (h : Rl R F ζ) {a b d a₁ b₁ c₁ d₁ : k} (h1 : R a b 0 d)
    (b0 : b ≠ 0) (h3 : R a₁ b₁ c₁ d₁) (c0 : c₁ ≠ 0) : ∃ β, β ≠ 0 ∧ ∀ a' ∈ F, ∀ b' ∈ F, ∀ c' ∈ F, ∀ d' ∈ F,
      a' * d' - b' * c' = 1 → R a' (β * b') (c' / β) d' := by
  have h2 : ζ ^ 2 ≠ 1 := hz.pow_ne_one_of_pos_of_lt (by omega) (by omega)
  have z0 := h.z0
  have zF : ζ ∈ F := by
    have e : ((p ^ f : ℕ) : ZMod N) = (1 : ℕ) := by push_cast; rw [← ho, pow_orderOf_eq_one]
    rw [ZMod.natCast_eq_natCast_iff, hz.eq_orderOf] at e
    rw [hF, ← pow_mod_orderOf, e, pow_mod_orderOf, pow_one]
  obtain ⟨t, t0, ht⟩ := h.unip h2 h1 b0
  let T : AddSubgroup k :=
    { carrier := {t | R 1 t 0 1}
      zero_mem' := h.one
      add_mem' := fun h1 h2 => by simpa using h.mul h2 h1
      neg_mem' := fun h1 => by simpa using h.inv h1 }
  obtain ⟨S, hS, hS1⟩ := h.fin
  have hU : ∀ r ∈ F, r * t ∈ T := fun r hr => mul_mem_of_pow_eq_self_of_sq_stable hp hz hodd ho T (hS.subset fun s hs => (hS1 hs).1) ht t0 (fun s hs => by
    change R 1 _ 0 1
    convert h.mul (h.mul h.x hs) (h.inv h.x) using 1 <;> field_simp <;> ring) ((hF r).1 hr)
  refine ⟨t, t0, fun a' ha b' hb c' hc d' hd e => (h.scale t0).all zF h2 (fun r hr => ?_) (a := a₁) (b := b₁ / t)
    (c := c₁ * t) (d := d₁) ?_ (mul_ne_zero c0 t0) ha hb hc hd e⟩
  · rw [zero_div, mul_comm]; exact hU r hr
  · convert h3 using 1 <;> field_simp
end TotallyRealModularity.D.k
end
end
section
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.k
variable (G : Type) {X : Type} [Group G] [Fintype G] [MulAction G X]
def Two (X : Type) [MulAction G X] : Prop := ∀ g : G, g ≠ 1 → ∃ P P' : X, ∀ z, g • z = z ↔ z = P ∨ z = P'
def ca (P : X) : ℕ := #{g : G | g ≠ 1 ∧ g • P = P}
def cb (P : X) : ℕ := #{g : G | g ≠ 1 ∧ g • P = P ∧ ∀ z : X, g • z = z → z = P}
def OrbitFinset (P : X) : Finset X := univ.image fun g : G => g • P
def StabilizerWeightSum (A : Finset X) : ℕ := ∑ P ∈ A, (ca G P + cb G P)
def Inv (A : Finset X) : Prop := ∀ g : G, ∀ P ∈ A, g • P ∈ A
variable {G}
theorem mem_orbitFinset {P z : X} : z ∈ OrbitFinset G P ↔ ∃ g : G, g • P = z := by simp [OrbitFinset]
theorem self_mem_orbitFinset (P : X) : P ∈ OrbitFinset G P := mem_orbitFinset.2 ⟨1, one_smul _ _⟩
theorem ca_add_one_eq_card_stabilizer (P : X) : ca G P + 1 = Nat.card (MulAction.stabilizer G P) := by
  have : (univ.filter fun g : G => g • P = P) = insert 1 (univ.filter fun g : G => g ≠ 1 ∧ g • P = P) := by
    ext g; by_cases h : g = 1 <;> simp [h]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ca, ← card_insert_of_notMem (a := (1 : G)) (by simp), ← this]
  simp
theorem card_Ob_mul_ca_add_one (P : X) : #(OrbitFinset G P) * (ca G P + 1) = Fintype.card G := by
  have h : ((OrbitFinset G P : Finset X) : Set X) = MulAction.orbit G P := by
    ext z; simp [mem_orbitFinset, MulAction.mem_orbit_iff]
  rw [ca_add_one_eq_card_stabilizer, ← Set.ncard_coe_finset, h, ← MulAction.index_stabilizer, Subgroup.index_mul_card,
    Nat.card_eq_fintype_card]
theorem fix_conj (u g : G) (z : X) : (u * g * u⁻¹) • z = z ↔ g • (u⁻¹ • z) = u⁻¹ • z := by
  rw [mul_smul, mul_smul, smul_eq_iff_eq_inv_smul]
theorem ca_smul_eq (u : G) (P : X) : ca G (u • P) = ca G P := by
  symm; refine card_equiv (MulAut.conj u).toEquiv fun g => ?_
  simp [fix_conj]
theorem stabilizerCount_smul (u : G) (P : X) : cb G (u • P) = cb G P := by
  symm; refine card_equiv (MulAut.conj u).toEquiv fun g => ?_
  simp only [mem_filter, mem_univ, true_and, MulEquiv.toEquiv_eq_coe, EquivLike.coe_coe, MulAut.conj_apply, fix_conj,
    inv_smul_smul, ne_eq, conj_eq_one_iff]
  refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z hz => ?_⟩
  · rw [← h _ hz, smul_inv_smul]
  · exact MulAction.injective u (h (u • z) (by simpa using hz))
theorem Wt_orbitFinset_add_card (P : X) : StabilizerWeightSum G (OrbitFinset G P) + #(OrbitFinset G P) = Fintype.card G + #(OrbitFinset G P) * cb G P := by
  have : StabilizerWeightSum G (OrbitFinset G P) = #(OrbitFinset G P) * (ca G P + cb G P) := by
    rw [StabilizerWeightSum, sum_congr rfl (g := fun _ => ca G P + cb G P), sum_const, smul_eq_mul]
    intro z hz; obtain ⟨g, rfl⟩ := mem_orbitFinset.1 hz; rw [ca_smul_eq, stabilizerCount_smul]
  rw [this, ← card_Ob_mul_ca_add_one P]; ring
theorem Inv.sub {A : Finset X} (h : Inv G A) {P : X} (hP : P ∈ A) : OrbitFinset G P ⊆ A := fun z hz => by
  obtain ⟨g, rfl⟩ := mem_orbitFinset.1 hz; exact h g P hP
theorem Inv.diff {A : Finset X} (h : Inv G A) (P : X) : Inv G (A \ OrbitFinset G P) := fun g z hz => by
  rw [mem_sdiff] at hz ⊢
  refine ⟨h g z hz.1, fun h' => hz.2 ?_⟩
  obtain ⟨u, hu⟩ := mem_orbitFinset.1 h'
  exact mem_orbitFinset.2 ⟨g⁻¹ * u, by rw [mul_smul, hu, inv_smul_smul]⟩
theorem invariant_orbitFinset (P : X) : Inv G (OrbitFinset G P) := fun g z hz => by
  obtain ⟨u, rfl⟩ := mem_orbitFinset.1 hz; exact mem_orbitFinset.2 ⟨g * u, mul_smul _ _ _⟩
def Gd (G : Type) [Group G] [Fintype G] [MulAction G X] (A : Finset X) : Prop := Inv G A ∧ ∀ P ∈ A, 0 < ca G P
theorem Gd.diff {A : Finset X} (h : Gd G A) (P : X) : Gd G (A \ OrbitFinset G P) :=
  ⟨h.1.diff P, fun z hz => h.2 z (mem_sdiff.1 hz).1⟩
theorem Gd.rem {A : Finset X} (h : Gd G A) {P : X} (hP : P ∈ A) :
    StabilizerWeightSum G A + #(OrbitFinset G P) = StabilizerWeightSum G (A \ OrbitFinset G P) + Fintype.card G + #(OrbitFinset G P) * cb G P := by
  have := sum_sdiff (f := fun z => ca G z + cb G z) (h.1.sub hP)
  have h2 := Wt_orbitFinset_add_card (G := G) P
  simp only [StabilizerWeightSum] at *; omega
theorem half {P : X} (h : 0 < ca G P) : 2 * #(OrbitFinset G P) ≤ Fintype.card G := by
  rw [← card_Ob_mul_ca_add_one P]; nlinarith
theorem Gd.big {A : Finset X} (h : Gd G A) : A = ∅ ∨ Fintype.card G ≤ 2 * StabilizerWeightSum G A := by
  rcases A.eq_empty_or_nonempty with h0 | ⟨P, hP⟩
  · exact Or.inl h0
  · have := h.rem hP; have := half (h.2 P hP); right; omega
theorem Gd.big' {A : Finset X} (h : Gd G A) : StabilizerWeightSum G A = 0 ∨ Fintype.card G ≤ 2 * StabilizerWeightSum G A :=
  h.big.imp_left fun e => by simp [e, StabilizerWeightSum]
theorem ca_pos_iff_exists_smul_eq {P : X} : 0 < ca G P ↔ ∃ g : G, g ≠ 1 ∧ g • P = P := by
  simp [ca, card_pos, Finset.Nonempty]
theorem total (h : Two G X) : ∃ Y : Finset X, Gd G Y ∧ (∀ P, 0 < ca G P → P ∈ Y) ∧ StabilizerWeightSum G Y + 2 = 2 * Fintype.card G := by
  choose P P' hP using fun g : {g : G // g ≠ 1} => h g.1 g.2
  obtain ⟨Y, hY⟩ : ∃ Y : Finset X, ∀ z, z ∈ Y ↔ 0 < ca G z := by
    refine ⟨univ.image P ∪ univ.image P', fun z => ?_⟩
    simp only [ca_pos_iff_exists_smul_eq, mem_union, mem_image, mem_univ, true_and]
    constructor
    · rintro (⟨g, rfl⟩ | ⟨g, rfl⟩) <;> exact ⟨g.1, g.2, (hP g _).2 (by simp)⟩
    · rintro ⟨g, h1, h2⟩
      exact ((hP ⟨g, h1⟩ z).1 h2).imp (fun e => ⟨_, e.symm⟩) fun e => ⟨_, e.symm⟩
  refine ⟨Y, ⟨fun g z hz => (hY _).2 (by rw [ca_smul_eq]; exact (hY _).1 hz), fun z => (hY z).1⟩, fun z => (hY z).2, ?_⟩
  have e1 : StabilizerWeightSum G Y = ∑ g : G, (#{z ∈ Y | g ≠ 1 ∧ g • z = z} + #{z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z}) := by
    simp only [StabilizerWeightSum, ca, cb, card_filter, ← sum_add_distrib]; exact sum_comm
  have e2 : ∀ g : G, (#{z ∈ Y | g ≠ 1 ∧ g • z = z} + #{z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z}) =
      if g ≠ 1 then 2 else 0 := by
    intro g
    split_ifs with h1
    · obtain ⟨a, b, hab⟩ := h g h1
      have hy : ∀ z : X, g • z = z → z ∈ Y := fun z hz => (hY z).2 (ca_pos_iff_exists_smul_eq.2 ⟨g, h1, hz⟩)
      have f1 : {z ∈ Y | g ≠ 1 ∧ g • z = z} = {a, b} := by
        ext z; simp only [mem_filter, mem_insert, mem_singleton, ← hab]; exact ⟨fun h => h.2.2, fun h => ⟨hy z h, h1, h⟩⟩
      rw [f1]
      by_cases e : a = b
      · subst e
        have f2 : {z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z} = {a} := by
          ext z; simp only [mem_filter, mem_singleton, hab, or_self]
          exact ⟨fun h => h.2.2.1, fun h => ⟨hy z ((hab z).2 (Or.inl h)), h1, h, fun y e => e.trans h.symm⟩⟩
        rw [f2]; simp
      · have f2 : {z ∈ Y | g ≠ 1 ∧ g • z = z ∧ ∀ y : X, g • y = y → y = z} = ∅ :=
          filter_eq_empty_iff.2 fun z _ h =>
            e ((h.2.2 a ((hab a).2 (Or.inl rfl))).trans (h.2.2 b ((hab b).2 (Or.inr rfl))).symm)
        rw [f2, card_pair e]; simp
    · simp [not_not.1 h1]
  rw [e1, sum_congr rfl fun g _ => e2 g, ← sum_filter, sum_const, filter_ne', card_erase_of_mem (mem_univ _), card_univ]
  have : 0 < Fintype.card G := Fintype.card_pos
  simp only [smul_eq_mul]; omega
theorem free_dvd (A : Finset X) (h : Inv G A) (h0 : ∀ P ∈ A, ca G P = 0) : Fintype.card G ∣ #A := by
  induction A using Finset.strongInduction with
  | H A ih =>
    rcases A.eq_empty_or_nonempty with rfl | ⟨P, hP⟩
    · simp
    · have h1 := ih (A \ OrbitFinset G P) (sdiff_ssubset (h.sub hP) ⟨P, self_mem_orbitFinset P⟩) (h.diff P) fun z hz => h0 z (mem_sdiff.1 hz).1
      have h2 := card_Ob_mul_ca_add_one (G := G) P
      rw [h0 P hP, zero_add, mul_one] at h2
      rw [← card_sdiff_add_card_eq_card (h.sub hP), h2]; exact dvd_add h1 dvd_rfl
theorem frob (h : Two G X) (P : X) (hP : ∀ g : G, g • P = P) (A : Finset X) (hA : Inv G A) (hn : P ∉ A) :
    #A = 0 ∨ #A = cb G P + 1 ∨ Fintype.card G ≤ #A := by
  by_cases h0 : ∀ z ∈ A, ca G z = 0
  · rcases Nat.eq_zero_or_pos #A with e | e
    · exact Or.inl e
    · exact Or.inr (Or.inr (Nat.le_of_dvd e (free_dvd A hA h0)))
  push Not at h0
  obtain ⟨R, hR, hR0⟩ := h0
  have hR1 := Nat.pos_of_ne_zero hR0
  have hne : R ≠ P := fun e => hn (e ▸ hR)
  obtain ⟨Y, hY, hY1, hY2⟩ := total h
  have oP : OrbitFinset G P = {P} := by ext z; simp [mem_orbitFinset, hP, eq_comm]
  have hPY : P ∈ Y := hY1 P (by obtain ⟨g, h1, _⟩ := ca_pos_iff_exists_smul_eq.1 hR1; exact ca_pos_iff_exists_smul_eq.2 ⟨g, h1, hP g⟩)
  have hb : cb G R = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ hg => hne (hg.2.2 P (hP g)).symm)
  have r1 := hY.rem hPY
  have r2 := (hY.diff P).rem (P := R) (by simp [oP, hne, hY1 R hR1])
  have r3 := half hR1
  have r4 := ((hY.diff P).diff R).big
  rw [hb] at r2
  have c1 : #(OrbitFinset G P) = 1 := by rw [oP]; rfl
  rw [c1] at r1
  rcases r4 with r4 | r4
  swap
  · omega
  have r5 : StabilizerWeightSum G ((Y \ OrbitFinset G P) \ OrbitFinset G R) = 0 := by rw [r4]; rfl
  have hd := free_dvd (A \ OrbitFinset G R) (hA.diff R) fun z hz => by
    by_contra hc
    have : z ∈ (Y \ OrbitFinset G P) \ OrbitFinset G R := by
      rw [mem_sdiff] at hz
      simp only [mem_sdiff, oP, mem_singleton]
      exact ⟨⟨hY1 z (Nat.pos_of_ne_zero hc), fun e => hn (e ▸ hz.1)⟩, hz.2⟩
    simp [r4] at this
  have := card_sdiff_add_card_eq_card (hA.sub hR)
  rcases Nat.eq_zero_or_pos #(A \ OrbitFinset G R) with e | e
  · omega
  · have := Nat.le_of_dvd e hd; omega
end TotallyRealModularity.D.k
end
end
section
set_option linter.unusedSectionVars false
open Finset
open scoped Classical
noncomputable section
namespace TotallyRealModularity.D.k
variable {G : Type} {X : Type} [Group G] [Fintype G] [MulAction G X]
theorem Two.sub (h : Two G X) (S : Subgroup G) : Two S X := fun g hg => h g.1 fun e => hg (Subtype.ext e)
theorem Inv.res {A : Finset X} (h : Inv G A) (S : Subgroup G) : Inv S A := fun g => h g.1
theorem cb_stabilizer_eq (P : X) : cb (MulAction.stabilizer G P) P = cb G P := by
  refine card_bij (fun g _ => g.1) (fun g hg => ?_) (fun _ _ _ _ e => Subtype.ext e) fun g hg => ?_
  · simp only [mem_filter, mem_univ, true_and] at hg ⊢
    exact ⟨fun e => hg.1 (Subtype.ext e), hg.2⟩
  · simp only [mem_filter, mem_univ, true_and] at hg ⊢
    exact ⟨⟨g, hg.2.1⟩, ⟨fun e => hg.1 (congrArg Subtype.val e), hg.2⟩, rfl⟩
theorem orb_size (h : Two G X) (P : X) : #(OrbitFinset G P) = 1 ∨ #(OrbitFinset G P) = cb G P + 2 ∨ ca G P + 2 ≤ #(OrbitFinset G P) := by
  have hI : Inv (MulAction.stabilizer G P) ((OrbitFinset G P).erase P) := fun g z hz => by
    rw [mem_erase] at hz ⊢
    refine ⟨fun e => hz.1 (MulAction.injective g (e.trans g.2.symm)), invariant_orbitFinset P g.1 z hz.2⟩
  have := frob (h.sub (MulAction.stabilizer G P)) P (fun g => g.2) _ hI (notMem_erase _ _)
  rw [cb_stabilizer_eq, ← Nat.card_eq_fintype_card, ← ca_add_one_eq_card_stabilizer] at this
  have h2 := card_erase_add_one (self_mem_orbitFinset (G := G) P)
  omega
theorem dvd_orb (h : Two G X) {A B P : X} (hne : A ≠ B) (hAB : ∀ g : G, g • A = A → g • B = B) (hA : A ∉ OrbitFinset G P)
    (hB : B ∉ OrbitFinset G P) : ca G A + 1 ∣ #(OrbitFinset G P) := by
  rw [ca_add_one_eq_card_stabilizer, Nat.card_eq_fintype_card]
  refine free_dvd _ ((invariant_orbitFinset P).res _) fun z hz => Nat.eq_zero_of_not_pos fun h0 => ?_
  obtain ⟨g, h1, h2⟩ := ca_pos_iff_exists_smul_eq.1 h0
  obtain ⟨a, b, hab⟩ := h.sub _ g h1
  have e1 := (hab A).1 g.2
  have e2 := (hab B).1 (hAB g.1 g.2)
  have e3 := (hab z).1 h2
  have n1 : z ≠ A := fun e => hA (e ▸ hz)
  have n2 : z ≠ B := fun e => hB (e ▸ hz)
  grind
theorem arith_wild {N e h nA n a b : ℕ} (hN : 7 ≤ N) (hNe : N ∣ e) (h1 : nA * e = h) (h2 : n * (a + 1) = h) (he : e ∣ n)
    (hn : 0 < n) (h3 : nA + n = 2 + n * b) (hb : 3 ≤ b) (hb2 : ¬ N ∣ b + 2) (h4 : n = 1 ∨ n = b + 2 ∨ a + 2 ≤ n) : False := by
  rcases h4 with h4 | h4 | h4
  · subst h4; have := Nat.le_of_dvd one_pos (hNe.trans he); omega
  · exact hb2 (h4 ▸ hNe.trans he)
  obtain ⟨m, hm⟩ := he
  have he0 : 0 < e := Nat.pos_of_ne_zero fun e0 => by simp [e0] at hm; omega
  have h5 : nA = m * (a + 1) := Nat.eq_of_mul_eq_mul_right he0 (by rw [h1, ← h2, hm]; ring)
  have h6 : m ∣ 2 := by
    have d1 : m ∣ n := ⟨e, by rw [hm]; ring⟩
    have d2 : m ∣ 2 + n * b := h3 ▸ dvd_add ⟨_, h5⟩ d1
    exact (Nat.dvd_add_left (d1.mul_right b)).1 d2
  have := Nat.le_of_dvd two_pos h6
  nlinarith [Nat.mul_le_mul_left n hb, Nat.mul_le_mul_right (a + 1) this]
theorem arith_tame {h nA n1 n2 a1 a2 : ℕ} (h0 : 7 * nA ≤ h) (h3 : 3 ≤ nA) (h1 : n1 * (a1 + 1) = h) (h2 : n2 * (a2 + 1) = h)
    (p1 : 0 < a1) (p2 : 0 < a2) (e : nA + n1 + n2 = h + 2) : False := by
  have k : ∀ n a, n * (a + 1) = h → 0 < a → 2 * n = h ∨ 3 * n ≤ h := fun n a hh ha => by
    rcases Nat.eq_or_lt_of_le ha with r | r
    · left; rw [← hh, ← r]; ring
    · right; nlinarith
  have := k _ _ h1 p1; have := k _ _ h2 p2; omega
theorem count_main (h : Two G X) {A B : X} (hne : A ≠ B) (hAB : ∀ g : G, g • A = A ↔ g • B = B) {N : ℕ} (hN : 7 ≤ N)
    (hd : N ∣ ca G A + 1) (hw : ∀ P : X, cb G P = 0 ∨ (3 ≤ cb G P ∧ ¬ N ∣ cb G P + 2)) (u : G) : u • A = A ∨ u • A = B := by
  by_contra hu
  push Not at hu
  obtain ⟨Y, hY, hY1, hY2⟩ := total h
  have hab : ca G B = ca G A := by simp only [ca, hAB]
  have he := Nat.le_of_dvd (Nat.succ_pos _) hd
  have bA : cb G A = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ hg => hne (hg.2.2 B ((hAB g).1 hg.2.1)).symm)
  have bB : cb G B = 0 := card_eq_zero.2 (filter_eq_empty_iff.2 fun g _ hg => hne (hg.2.2 A ((hAB g).2 hg.2.1)))
  have oA := card_Ob_mul_ca_add_one (G := G) A
  have oB := card_Ob_mul_ca_add_one (G := G) B
  have h7 : 7 * #(OrbitFinset G A) ≤ Fintype.card G := by rw [← oA]; nlinarith
  have r1 := hY.rem (hY1 A (by omega))
  rw [bA] at r1
  have g1 := hY.diff A
  have uA : u • A ∈ OrbitFinset G A := mem_orbitFinset.2 ⟨u, rfl⟩
  by_cases hB : B ∈ OrbitFinset G A
  swap
  · have r2 := g1.rem (P := B) (mem_sdiff.2 ⟨hY1 B (by omega), hB⟩)
    have : #(OrbitFinset G B) = #(OrbitFinset G A) := Nat.eq_of_mul_eq_mul_right (Nat.succ_pos (ca G A)) (by rw [hab] at oB; exact oB.trans oA.symm)
    have r3 := (g1.diff B).big'
    have r4 : 1 < #(OrbitFinset G A) := one_lt_card.2 ⟨_, uA, _, self_mem_orbitFinset A, hu.1⟩
    rw [bB] at r2; omega
  have h3 : 2 < #(OrbitFinset G A) := two_lt_card.2 ⟨_, uA, _, self_mem_orbitFinset A, _, hB, hu.1, hu.2, hne⟩
  by_cases hz : ∀ P ∈ Y \ OrbitFinset G A, cb G P = 0
  · have ne : ∀ Z : Finset X, 0 < StabilizerWeightSum G Z → ∃ P, P ∈ Z := fun Z h0 => nonempty_iff_ne_empty.2 fun e => by simp [e, StabilizerWeightSum] at h0
    obtain ⟨P, hP⟩ := ne (Y \ OrbitFinset G A) (by omega)
    have r2 := g1.rem hP
    rw [hz P hP] at r2
    obtain ⟨R, hR⟩ := ne ((Y \ OrbitFinset G A) \ OrbitFinset G P) (by omega)
    have r3 := (g1.diff P).rem hR
    rw [hz R (mem_sdiff.1 hR).1] at r3
    have p1 := g1.2 P hP
    have p2 := (g1.diff P).2 R hR
    have := half p1
    have := half p2
    have r4 := ((g1.diff P).diff R).big'
    exact arith_tame h7 h3 (card_Ob_mul_ca_add_one P) (card_Ob_mul_ca_add_one R) p1 p2 (by omega)
  push Not at hz
  obtain ⟨P, hP, hb⟩ := hz
  obtain ⟨b3, hb2⟩ := (hw P).resolve_left hb
  have r2 := g1.rem hP
  have r3 := (g1.diff P).big'
  have nb := Nat.mul_le_mul_left #(OrbitFinset G P) b3
  have no : ∀ z : X, cb G z = 0 → z ∉ OrbitFinset G P := fun z h0 hz => by
    obtain ⟨g, rfl⟩ := mem_orbitFinset.1 hz; rw [stabilizerCount_smul] at h0; exact hb h0
  exact arith_wild hN hd oA (card_Ob_mul_ca_add_one P) (dvd_orb h hne (fun g => (hAB g).1) (no A bA) (no B bB))
    (card_pos.2 ⟨P, self_mem_orbitFinset P⟩) (by omega) b3 hb2 (orb_size h P)
theorem exists_cb_add_one_eq_pow {p : ℕ} (hp : p.Prime) (P : X) (W : Subgroup G)
    (hW : ∀ g : G, g ∈ W ↔ g = 1 ∨ (g • P = P ∧ ∀ z : X, g • z = z → z = P)) (hq : ∀ g ∈ W, g ^ p = 1) :
    ∃ j, cb G P + 1 = p ^ j := by
  have := Fact.mk hp
  have : IsPGroup p W := fun g => ⟨1, Subtype.ext (by simpa using hq g.1 g.2)⟩
  obtain ⟨j, hj⟩ := IsPGroup.iff_card.1 this
  refine ⟨j, ?_⟩
  have e : (univ.filter fun g : G => g ∈ W) =
      insert 1 (univ.filter fun g : G => g ≠ 1 ∧ g • P = P ∧ ∀ z : X, g • z = z → z = P) := by
    ext g; by_cases h : g = 1 <;> simp [h, hW]
  rw [← hj, Nat.card_eq_fintype_card, Fintype.card_subtype, cb, ← card_insert_of_notMem (a := (1 : G)) (by simp), ← e]
end TotallyRealModularity.D.k
end
end
section
set_option linter.unusedSectionVars false
open scoped Classical OnePoint
open OnePoint
noncomputable section
namespace TotallyRealModularity.D.k
variable {k : Type} [Field k]
theorem smul_coe_eq_self_iff_quadratic (g : GL (Fin 2) k) (c : k) :
    g • (c : OnePoint k) = c ↔ g 1 0 * (c * c) + (g 1 1 - g 0 0) * c + -g 0 1 = 0 := by
  rw [← Matrix.GeneralLinearGroup.fixpointPolynomial_aeval_eq_zero_iff]
  simp [Matrix.GeneralLinearGroup.fixpointPolynomial, sq, sub_eq_add_neg]
theorem d_ne (g : GL (Fin 2) k) (h : g 1 0 = 0) : g 1 1 ≠ 0 := fun e => g.det_ne_zero (by simp [Matrix.det_fin_two, h, e])
theorem two_gl [IsAlgClosed k] (h2 : (2 : k) ≠ 0) (g : GL (Fin 2) k) (hg : ¬ ∀ z : OnePoint k, g • z = z) :
    ∃ P P' : OnePoint k, ∀ z, g • z = z ↔ z = P ∨ z = P' := by
  by_cases hc : g 1 0 = 0
  · by_cases hd : g 1 1 - g 0 0 = 0
    · have hb : g 0 1 ≠ 0 := fun hb => hg fun z => by
        induction z using OnePoint.rec <;> simp [smul_coe_eq_self_iff_quadratic, smul_infty_eq_self_iff, hc, hd, hb]
      refine ⟨∞, ∞, fun z => ?_⟩
      induction z using OnePoint.rec <;> simp [smul_coe_eq_self_iff_quadratic, smul_infty_eq_self_iff, hc, hd, hb]
    · refine ⟨∞, (g 0 1 / (g 1 1 - g 0 0) : k), fun z => ?_⟩
      induction z using OnePoint.rec with
      | infty => simp [smul_infty_eq_self_iff, hc]
      | coe z => simp [smul_coe_eq_self_iff_quadratic, hc, eq_div_iff hd, mul_comm z, add_neg_eq_zero]
  · have : NeZero (2 : k) := ⟨h2⟩
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_eq_mul_self (discrim (g 1 0) (g 1 1 - g 0 0) (-g 0 1))
    refine ⟨((-(g 1 1 - g 0 0) + s) / (2 * g 1 0) : k), ((-(g 1 1 - g 0 0) - s) / (2 * g 1 0) : k), fun z => ?_⟩
    induction z using OnePoint.rec with
    | infty => simp [smul_infty_eq_self_iff, hc]
    | coe z => rw [smul_coe_eq_self_iff_quadratic, quadratic_eq_zero_iff hc hs, coe_eq_coe, coe_eq_coe]
def IsTranslationBy (σ : Equiv.Perm (OnePoint k)) (t : k) : Prop := σ ∞ = ∞ ∧ ∀ z : k, σ z = (z + t : k)
theorem IsTranslationBy.one : IsTranslationBy (1 : Equiv.Perm (OnePoint k)) 0 := ⟨rfl, fun z => by simp⟩
theorem IsTranslationBy.mul {σ τ : Equiv.Perm (OnePoint k)} {s t : k} (h : IsTranslationBy σ s) (h' : IsTranslationBy τ t) : IsTranslationBy (σ * τ) (t + s) :=
  ⟨by simp [h.1, h'.1], fun z => by simp [h.2, h'.2, add_assoc]⟩
theorem IsTranslationBy.eq_one {σ : Equiv.Perm (OnePoint k)} (h : IsTranslationBy σ 0) : σ = 1 := by
  ext z; induction z using OnePoint.rec <;> simp [h.1, h.2]
theorem IsTranslationBy.pow {σ : Equiv.Perm (OnePoint k)} {s : k} (h : IsTranslationBy σ s) (n : ℕ) : IsTranslationBy (σ ^ n) (n * s) := by
  induction n with
  | zero => simpa using IsTranslationBy.one
  | succ n ih => have := h.mul ih; rwa [← pow_succ', show (n : k) * s + s = (n + 1 : ℕ) * s by push_cast; ring] at this
def TranslationSubgroup (k : Type) [Field k] : Subgroup (Equiv.Perm (OnePoint k)) where
  carrier := {σ | ∃ t, IsTranslationBy σ t}
  one_mem' := ⟨0, IsTranslationBy.one⟩
  mul_mem' := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.mul h'⟩
  inv_mem' := fun {σ} ⟨t, h⟩ => ⟨-t, by rw [Equiv.Perm.inv_eq_iff_eq, h.1], fun z => by
    rw [Equiv.Perm.inv_eq_iff_eq, h.2]; simp⟩
abbrev ph (k : Type) [Field k] : GL (Fin 2) k →* Equiv.Perm (OnePoint k) := MulAction.toPermHom _ _
theorem mem_translationSubgroup_iff (g : GL (Fin 2) k) :
    ph k g ∈ TranslationSubgroup k ↔ ph k g = 1 ∨ (ph k g ∞ = ∞ ∧ ∀ z : OnePoint k, ph k g z = z → z = ∞) := by
  constructor
  · rintro ⟨t, h⟩
    by_cases h0 : t = 0
    · exact Or.inl (h0 ▸ h).eq_one
    · refine Or.inr ⟨h.1, fun z => ?_⟩
      induction z using OnePoint.rec with
      | infty => simp
      | coe z => rw [h.2]; simp [h0]
  · rintro (h | ⟨h1, h2⟩)
    · exact h ▸ one_mem _
    have hc : g 1 0 = 0 := smul_infty_eq_self_iff.1 h1
    have hd : g 1 1 - g 0 0 = 0 := by
      by_contra hd
      refine coe_ne_infty _ (h2 (g 0 1 / (g 1 1 - g 0 0) : k) ((smul_coe_eq_self_iff_quadratic g _).2 ?_))
      rw [hc]; field_simp; ring
    refine ⟨g 0 1 / g 1 1, h1, fun z => ?_⟩
    have := d_ne g hc
    change g • (z : OnePoint k) = _
    rw [smul_some_eq_ite, hc, ← sub_eq_zero.1 hd]
    simp only [zero_mul, zero_add, this, if_false, coe_eq_coe]; field_simp
theorem trans_gl (P : OnePoint k) : ∃ Y : GL (Fin 2) k, Y • (∞ : OnePoint k) = P := by
  induction P using OnePoint.rec with
  | infty => exact ⟨1, one_smul _ _⟩
  | coe z => exact ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![z, 1; 1, 0] (by simp), by simp [smul_infty_eq_ite]⟩
theorem exists_cb_add_one_eq_pow_gl_two {p : ℕ} (hp : p.Prime) [CharP k p] (H : Subgroup (GL (Fin 2) k)) [Fintype (H.map (ph k))] (P : OnePoint k) :
    ∃ j, cb (H.map (ph k)) P + 1 = p ^ j := by
  obtain ⟨Y, rfl⟩ := trans_gl P
  refine exists_cb_add_one_eq_pow hp _ ((TranslationSubgroup k).comap ((MulAut.conj (ph k Y)⁻¹).toMonoidHom.comp (Subgroup.subtype _))) ?_ ?_
  · rintro ⟨_, g, hg, rfl⟩
    have e : (ph k Y)⁻¹ * ph k g * (ph k Y)⁻¹⁻¹ = ph k (Y⁻¹ * g * Y⁻¹⁻¹) := by simp only [map_mul, map_inv]
    change (ph k Y)⁻¹ * ph k g * (ph k Y)⁻¹⁻¹ ∈ TranslationSubgroup k ↔ _
    rw [e, mem_translationSubgroup_iff]
    refine or_congr (by rw [← e, conj_eq_one_iff, Subtype.ext_iff]; rfl) ?_
    change (Y⁻¹ * g * Y⁻¹⁻¹) • (∞ : OnePoint k) = ∞ ∧ (∀ z : OnePoint k, (Y⁻¹ * g * Y⁻¹⁻¹) • z = z → z = ∞) ↔
      g • Y • (∞ : OnePoint k) = Y • ∞ ∧ ∀ z : OnePoint k, g • z = z → z = Y • ∞
    simp only [mul_smul, inv_inv, inv_smul_eq_iff]
    refine and_congr_right fun _ => ⟨fun h z hz => ?_, fun h z hz => MulAction.injective Y (h _ hz)⟩
    rw [← h (Y⁻¹ • z) (by simpa using hz), smul_inv_smul]
  · rintro σ ⟨t, ht⟩
    have := ht.pow p
    rw [CharP.cast_eq_zero, zero_mul, ← map_pow] at this
    exact Subtype.ext (conj_eq_one_iff.1 this.eq_one)
theorem caseB {p N : ℕ} [IsAlgClosed k] [CharP k p] (H : Subgroup (GL (Fin 2) k)) {x : GL (Fin 2) k} {ζ : k}
    (hp : p.Prime) (h5 : 5 ≤ p) [Finite H] (hodd : Odd N) (hN : 7 ≤ N) (ho : ∀ i : ℕ, (p : ZMod N) ^ i ≠ -1)
    (hz : IsPrimitiveRoot ζ N) (hx : x.val = !![ζ, 0; 0, ζ⁻¹]) (hxH : x ∈ H) (hT : ∀ h ∈ H, h.val 1 0 = 0 ↔ h.val 0 1 = 0)
    (h : GL (Fin 2) k) (hh : h ∈ H) : (h.val 0 1 = 0 ∧ h.val 1 0 = 0) ∨ (h.val 0 0 = 0 ∧ h.val 1 1 = 0) := by
  have : Finite (H.map (ph k)) := Finite.of_surjective _ ((ph k).subgroupMap_surjective H)
  have := Fintype.ofFinite (H.map (ph k))
  have h2 : (2 : k) ≠ 0 := fun e => by
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast e)); omega
  have hT2 : Two (H.map (ph k)) (OnePoint k) := by
    rintro ⟨_, g, hg, rfl⟩ h1
    exact two_gl h2 g fun e => h1 (Subtype.ext (Equiv.ext e))
  have hAB : ∀ g : H.map (ph k), g • (∞ : OnePoint k) = ∞ ↔ g • ((0 : k) : OnePoint k) = (0 : k) := by
    rintro ⟨_, g, hg, rfl⟩
    change g • (∞ : OnePoint k) = ∞ ↔ g • ((0 : k) : OnePoint k) = (0 : k)
    rw [smul_infty_eq_self_iff, smul_coe_eq_self_iff_quadratic]; simpa using hT g hg
  have z0 : ζ ≠ 0 := hz.ne_zero (by omega)
  have hd : N ∣ ca (H.map (ph k)) (∞ : OnePoint k) + 1 := by
    rw [ca_add_one_eq_card_stabilizer]
    have e1 : x • (∞ : OnePoint k) = ∞ := smul_infty_eq_self_iff.2 (by simp [hx])
    have e2 := pow_card_eq_one' (x := (⟨⟨ph k x, x, hxH, rfl⟩, e1⟩ : MulAction.stabilizer (H.map (ph k)) (∞ : OnePoint k)))
    generalize Nat.card _ = m at e2 ⊢
    have e3 : ph k x ^ m = 1 := congrArg (fun g => g.1.1) e2
    have e4 : ∀ n : ℕ, (ph k x ^ n) ((1 : k) : OnePoint k) = (ζ ^ (2 * n) : k) := fun n => by
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        change x • ((ζ ^ (2 * n) : k) : OnePoint k) = _
        rw [smul_some_eq_ite]; simp [hx, z0]; ring
    have e5 := e4 m
    rw [e3, Equiv.Perm.one_apply, coe_eq_coe] at e5
    exact (Nat.coprime_two_right.2 hodd).dvd_of_dvd_mul_left (hz.dvd_of_pow_eq_one _ e5.symm)
  have hw : ∀ P : OnePoint k, cb (H.map (ph k)) P = 0 ∨ (3 ≤ cb (H.map (ph k)) P ∧ ¬ N ∣ cb (H.map (ph k)) P + 2) := fun P => by
    obtain ⟨j, hj⟩ := exists_cb_add_one_eq_pow_gl_two hp H P
    rcases j with _ | j
    · left; simpa using hj
    refine Or.inr ⟨?_, fun hd => ho (j + 1) ?_⟩
    · have : p ≤ p ^ (j + 1) := Nat.le_self_pow (by omega) p
      omega
    · have := (ZMod.natCast_eq_zero_iff _ _).2 hd
      rw [show cb (H.map (ph k)) P + 2 = p ^ (j + 1) + 1 by omega] at this
      push_cast at this; exact eq_neg_of_add_eq_zero_left this
  have hca : ca (H.map (ph k)) ((0 : k) : OnePoint k) = ca (H.map (ph k)) (∞ : OnePoint k) := by
    unfold ca; congr 1; ext g; simp [hAB]
  have c1 := count_main hT2 (infty_ne_coe _) hAB hN hd hw ⟨ph k h, h, hh, rfl⟩
  have c2 := count_main hT2 (coe_ne_infty _) (fun g => (hAB g).symm) hN (hca ▸ hd) hw ⟨ph k h, h, hh, rfl⟩
  change h • (∞ : OnePoint k) = ∞ ∨ h • (∞ : OnePoint k) = (0 : k) at c1
  change h • ((0 : k) : OnePoint k) = (0 : k) ∨ h • ((0 : k) : OnePoint k) = ∞ at c2
  by_cases hc : h.val 1 0 = 0
  · exact Or.inl ⟨(hT h hh).1 hc, hc⟩
  have hb : h.val 0 1 ≠ 0 := fun e => hc ((hT h hh).2 e)
  rw [smul_infty_eq_ite] at c1
  rw [smul_coe_eq_self_iff_quadratic, smul_some_eq_ite] at c2
  exact Or.inr ⟨by simpa [hc] using c1, by simpa [hb] using c2⟩
end TotallyRealModularity.D.k
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open AutomorphicRepresentationsGL (Cusp)
open PolarisedDeformation (Sph UnramifiedWithFrobeniusCharpoly Big)
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx)
noncomputable section
namespace TotallyRealModularity.D
abbrev RankTwoDworkFamily (N l : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (J : Jac l j) : Type := Fam N 2 (N - 1) l j J
abbrev RankTwoDworkParameters (N : ℕ) : Prop := Par₂ N 2 (N - 1) ∧ 7 ≤ N
def Ord (N p f : ℕ) : Prop := orderOf (p : ZMod N) = f ∧ 0 < f ∧ ∀ i : ℕ, (p : ZMod N) ^ i ≠ -1
variable {l N : ℕ} [Fact l.Prime] {j : Qb →+* Ql l} {J : Jac l j}
def eu (l : ℕ) [Fact l.Prime] (g : G) : (Ol l)ˣ := Units.map (EllipticTateModule.zO l).toMonoidHom (EllipticTateModule.ez l g)
def WeightZeroOneTwistedFibre (F : RankTwoDworkFamily N l j J) (a : Qb) : Rep 2 (Ol l) := TensorProductLifting.tw (F.R 1 a) fun g => eu l g ^ ((N - 3) / 2)
def IsMonomialMatrix₂ {k : Type} [Field k] (h : GL (Fin 2) k) : Prop := (h.val 0 1 = 0 ∧ h.val 1 0 = 0) ∨ (h.val 0 0 = 0 ∧ h.val 1 1 = 0)
def ExistsAuxiliaryModulusOfOrder : Prop := ∀ p a : ℕ, p.Prime → p ≠ 2 → 0 < a → ∃ N f, RankTwoDworkParameters N ∧ ¬ p ∣ N ∧ a ∣ f ∧ Ord N p f
def DicksonWithDiagonalElement : Prop := ∀ (p f N : ℕ) (k : Type) [Field k] [IsAlgClosed k] [CharP k p] (H : Subgroup (GL (Fin 2) k))
  (x : GL (Fin 2) k) (ζ : k), p.Prime → 5 ≤ p → Finite H → Odd N → 7 ≤ N → Ord N p f → IsPrimitiveRoot ζ N →
  x.val = !![ζ, 0; 0, ζ⁻¹] → x ∈ H → (∀ h ∈ H, h.val.det = 1 ∧ h.val.trace ^ p ^ f = h.val.trace) →
  (∀ h ∈ H, h.val 1 0 = 0) ∨ (∀ h ∈ H, h.val 0 1 = 0) ∨ (∀ h ∈ H, IsMonomialMatrix₂ h) ∨
    ∃ Y : GL (Fin 2) k, ∀ s : GL (Fin 2) k, HasFrobeniusFixedEntries (p ^ f) s → s.val.det = 1 → Y * s * Y⁻¹ ∈ H
def DihedralTraceIdentity (N p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) : Prop := ∃ (θ : G → (kl p)ˣ) (e : ZMod N) (c : ℕ) (B : Finset ℕ),
  IsHom (Gal (cyc (4 * N))) θ ∧ Sm (Gal (cyc (4 * N))) θ ∧ IsUnit e ∧
  (∀ g ∈ Gal (cyc (4 * N)), ((θ g : (kl p)ˣ) : kl p) ^ 2 * om p g ^ (N - 2) = 1) ∧
  ∀ (P : Ideal Zb) (φ : G) (Q : ℕ), P.IsMaximal → Off B P → Q = GaloisComparison.qq (cyc (4 * N)) P → Q.Prime →
    IsFrob (cyc (4 * N)) P φ → ∀ s ∈ FQx P Q, s ≠ 1 →
      rs p (j ((-1) ^ (N - 2) * cnt N 2 (N - 1) P (s ^ (Q - 2)) 1 Q)) =
        ∑ᶠ (w : Zb ⧸ P) (_ : w ∈ FQx P Q) (_ : w ^ 2 = 1 - s), ((θ φ⁻¹ : (kl p)ˣ) : kl p) *
          rs p (j (chr N P Q ((1 - w) * (1 + w) ^ (Q - 2)))) ^ e.val * rs p (j (chr 2 P Q w)) ^ c
def RankTwoDworkTraceIdentity : Prop := DworkFamily.M.KummerCoversOfLine → DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → ∀ (N p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : RankTwoDworkFamily N p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin 2) (kl p)), RankTwoDworkParameters N → ¬ p ∣ 2 * N → 24 < p → IsAdaptedBasisAtZero F p0 X0 →
  (∀ g, ScalesParameterByRootOfUnity N 2 (N - 1) g → IsMonomialMatrix₂ (X0⁻¹ * F.rhob g * X0)) → (∃ g, Geo g ∧ (X0⁻¹ * F.rhob g * X0).val 0 0 = 0) → DihedralTraceIdentity N p j
def DihedralTraceIdentityImpossible : Prop := ∀ (N p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (_ : Jac p j), RankTwoDworkParameters N → ¬ p ∣ 2 * N → 24 < p → ¬ DihedralTraceIdentity N p j
def CaseI2 : Prop := ∀ (N p : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : RankTwoDworkFamily N p j J)
  (p0 : MoretBaillyTheory.PlaceOverPoint₂ (0 : Qb)) (X0 : GL (Fin 2) (kl p)), RankTwoDworkParameters N → ¬ p ∣ 2 * N → 24 < p → IsAdaptedBasisAtZero F p0 X0 →
  ¬ ∀ g, Geo g → DworkFamily.M.IsDiagonalGL (X0⁻¹ * F.rhob g * X0)
structure Mon (F : RankTwoDworkFamily N l j J) (q : ℕ) (Y : GL (Fin 2) (kl l)) : Prop where
  sl : ∀ s : GL (Fin 2) (kl l), HasFrobeniusFixedEntries q s → s.val.det = 1 → ∃ g, Geo g ∧ F.rhob g = Y * s * Y⁻¹
  rat : ∀ g, ScalesParameterByRootOfUnity N 2 (N - 1) g → HasFrobeniusFixedEntries q (Y⁻¹ * F.rhob g * Y)
  det : ∀ g σ, ScalesParameterByRootOfUnity N 2 (N - 1) g → Over g σ → (F.rhob g).val.det * om l σ ^ (N - 2) = 1
def DworkFamilyMonodromyStatement : Prop := ∀ (N p f : ℕ) [Fact p.Prime] (j : Qb →+* Ql p) (J : Jac p j) (F : RankTwoDworkFamily N p j J), RankTwoDworkParameters N → ¬ p ∣ N → 24 < p →
  Ord N p f → ∃ Y, Mon F (p ^ f) Y
def MonodromyReduction : Prop := DicksonWithDiagonalElement → CaseI2 → RankTwoDworkTraceIdentity → DihedralTraceIdentityImpossible → DworkFamily.M.KummerCoversOfLine → DworkFamily.F.HilbertIrreducibilityGaloisForm₂ → DworkFamilyMonodromyStatement
def DworkFibreDeterminant : Prop := ∀ (N l q : ℕ) [Fact l.Prime] (j : Qb →+* Ql l) (J : Jac l j) (F : RankTwoDworkFamily N l j J) Y (K : Fld) (a : Qb), RankTwoDworkParameters N →
  l ≠ 2 → Mon F q Y → TR K → K0 N 2 (N - 1) ≤ K → a ∈ K → a ^ N ≠ 1 → ¬ l ∣ N → IsRep (Gal K) (WeightZeroOneTwistedFibre F a) ∧ AutomorphyLifting.UnrAe K (WeightZeroOneTwistedFibre F a) ∧
    (∀ g ∈ Gal K, eps l g * (gen (WeightZeroOneTwistedFibre F a) g).val.det = 1) ∧ ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → (N : Zb) ∉ P →
      (∀ O, IsValuationRingOf O P → O.valuation a < 1) → Unram K P (WeightZeroOneTwistedFibre F a)
def TwistedDworkCurveStatement : Prop := ∀ (N p q l : ℕ) [Fact p.Prime] [Fact l.Prime] jp jl (Jp : Jac p jp) (Jl : Jac l jl) (Fp : RankTwoDworkFamily N p jp Jp)
  (Fl : RankTwoDworkFamily N l jl Jl) Yp Yl (F : Fld) (ρb : Rep 2 (kl p)) (Z : GL (Fin 2) (kl p)) (S : Finset (Ideal Zb)), RankTwoDworkParameters N → p ≠ 2 → ¬ p ∣ N → ¬ l ∣ N →
  (∃ f, 0 < f ∧ q = p ^ f) → q ^ 2 < l → Mon Fp q Yp → Mon Fl l Yl → TR F → K0 N 2 (N - 1) ≤ F → IsOpenKernelHom (Gal F) ρb →
  (∀ g ∈ Gal F, HasFrobeniusFixedEntries q (Z⁻¹ * ρb g * Z) ∧ G.ek p g * (ρb g).val.det = 1) →
  (∀ P ∈ S, P.IsMaximal ∧ ∃ c, (c = 1 ∨ IsComplexConjugation₄ c) ∧ ∀ σ ∈ loc F P, (ρb σ = 1 ∧ red (WeightZeroOneTwistedFibre Fp 0) σ = 1) ∨
    (ρb σ = ρb c ∧ red (WeightZeroOneTwistedFibre Fp 0) σ = red (WeightZeroOneTwistedFibre Fp 0) c)) →
  ∃ (F' : Fld) (a : Qb), GalOver F F' ∧ TR F' ∧ a ∈ F' ∧ a ^ N ≠ 1 ∧ Iso (Gal F') ρb (red (WeightZeroOneTwistedFibre Fp a)) ∧
    Iso (Gal F') (red (WeightZeroOneTwistedFibre Fl 0)) (red (WeightZeroOneTwistedFibre Fl a)) ∧
    ∀ P ∈ S, ∀ g ∈ Gal F, loc F (g • P) ≤ Gal F' ∧ ∀ O, IsValuationRingOf O (g • P) → O.valuation a < 1
def CurvePointReduction : Prop := MoretBaillyTheory.MoretBaillyTotallyReal → DworkFibreDeterminant → TwistedDworkCurveStatement
def DworkFibreWeights : Prop := ∀ (N l : ℕ) [Fact l.Prime] j (J : Jac l j) (F : RankTwoDworkFamily N l j J) (K : Fld) (P : Ideal Zb) (a : Qb), RankTwoDworkParameters N →
  l ≡ 1 [MOD N] → 4 * N + 7 < l → FiniteDimensional ℚ K → K0 N 2 (N - 1) ≤ K → P.IsMaximal → (l : Zb) ∈ P → Dec P ≤ Gal K →
  a ∈ K → (∀ O, IsValuationRingOf O P → O.valuation a < 1) → Iso (loc K P) (red (WeightZeroOneTwistedFibre F 0)) (red (WeightZeroOneTwistedFibre F a)) → TameTaylorWilesSystems.Box 2 1 K P (WeightZeroOneTwistedFibre F a)
def DworkFibreWeightsImplication : Prop := DworkFamily.Z.StickelbergerHodgeTateWeights → DworkFibreWeights
def FermatFibreAutomorphicLargeImage : Prop := ∀ (N l : ℕ) [Fact l.Prime] j (J : Jac l j) (F : RankTwoDworkFamily N l j J) (ι : Ql l ≃+* ℂ), RankTwoDworkParameters N → l ≡ 1 [MOD N] →
  4 * N + 7 < l → (∀ (K : Fld) [NumberField K], TR K → K0 N 2 (N - 1) ≤ K → SplC l K →
    (∀ g ∈ Gal K, eps l g * (gen (WeightZeroOneTwistedFibre F 0) g).val.det = 1) → ∃ π : Cusp K (Fin 2), W2 π ∧
      (∀ P : Ideal Zb, P.IsMaximal → (N : Zb) ∉ P → Sph π P) ∧
      ∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P (WeightZeroOneTwistedFibre F 0) (hp2 π P hP)) ∧
  ∀ L : Fld, FiniteDimensional ℚ L → K0 N 2 (N - 1) ≤ L → UnramIn l L → (∃ g ∈ Gal L, g ∉ Gal (cyc N)) →
    Big L (red (WeightZeroOneTwistedFibre F 0)) ∧ ∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (red (WeightZeroOneTwistedFibre F 0) g).val.trace = 0
def InitialAutomorphyReduction : Prop := DworkFamily.Z.StickelbergerHodgeTateWeights → TotallyRealAndCMFunctoriality.FunctorialityTheorems → CentralCharacterFromSatake → FermatFibreAutomorphicLargeImage
def RAu : Prop := ∀ (p : ℕ) [Fact p.Prime] (K E₀ L : Fld) [NumberField K] [NumberField L] [IsCMField L] (ι : Ql p ≃+* ℂ)
  (π : Cusp K (Fin 2)) (r : Rep 2 (Ol p)) (ρb : Rep 2 (kl p)) (y : Qb), p ≠ 2 → L = K ⊔ E₀ → TR K → ImaginaryQuadratic E₀ → W2 π →
  IsRep (Gal K) r → (∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π P ∧ UnramifiedWithFrobeniusCharpoly ι K P r (hp2 π P hP)) → y ≠ 0 → y ^ 2 ∈ K →
  Irr (Gal L) ρb → Iso (Gal L) ρb (TensorProductLifting.tw (red r) fun g => if g y = y then 1 else -1) → G.IsResiduallyAutomorphicOverCM ι L ρb
def ResidualAutomorphyReduction : Prop := BcX → CuspCM → QCh → BaseChangeAndInduction.UnitaryIsobaricStrongMultiplicityOne → RAu
def DworkChangeOfPrime : Prop := ∀ (N p l : ℕ) [Fact p.Prime] [Fact l.Prime] jp jl (Jp : Jac p jp) (Jl : Jac l jl) (Fp : RankTwoDworkFamily N p jp Jp)
  (Fl : RankTwoDworkFamily N l jl Jl) (ιp : Ql p ≃+* ℂ) (ιl : Ql l ≃+* ℂ) (K E₀ L : Fld) [NumberField K] [NumberField L] [IsCMField L]
  (π : Cusp K (Fin 2)) (a : Qb) (ρb : Rep 2 (kl p)), RankTwoDworkParameters N → p ≠ 2 → ¬ p ∣ N → ¬ l ∣ N → (∀ x, ιl (jl x) = ιp (jp x)) → L = K ⊔ E₀ → TR K → ImaginaryQuadratic E₀ →
  K0 N 2 (N - 1) ≤ K → a ∈ K → a ^ N ≠ 1 → W2 π → AtS ιl E₀ π (WeightZeroOneTwistedFibre Fl a) → Iso (Gal K) ρb (red (WeightZeroOneTwistedFibre Fp a)) →
  Irr (Gal (L ⊔ cyc N)) ρb → G.IsResiduallyAutomorphicOverCM ιp L ρb
def PrimeSwitchReduction : Prop := HilbertGaloisRepresentation.WeightTwoHilbertGaloisRepExists → RAu → DworkChangeOfPrime
def SplitAutomorphyLiftingStep : Prop := ∃ C : ℕ, ∀ (l : ℕ) [Fact l.Prime] (F F' : Fld) [NumberField F'] (ι : Ql l ≃+* ℂ) (π₀ : Cusp F' (Fin 2))
  (T R : Rep 2 (Ol l)) (S : Set (Ideal Zb)) (B : Finset ℕ), C < l → GalOver F F' → TR F' → UnramIn l F' → W2 π₀ →
  (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → Sph π₀ P ∧ TameTaylorWilesSystems.Box 2 1 F' P R) → IsRep (Gal F') T → IsRep (Gal F') R →
  (∃ B : Finset ℕ, ∀ P hP, Off B P → Sph π₀ P ∧ UnramifiedWithFrobeniusCharpoly ι F' P T (hp2 π₀ P hP)) → AutomorphyLifting.UnrAe F' R →
  (∀ g ∈ Gal F', eps l g * (gen R g).val.det = 1) → Iso (Gal F') (red T) (red R) →
  (∀ P ∈ S, P.IsMaximal ∧ (l : Zb) ∉ P ∧ ¬ Off B P ∧ Dec P ≤ Gal F' ∧ Sph π₀ P ∧ Unram F' P R ∧ ∀ g ∈ Gal F, g • P ∈ S) →
  (∀ L : Fld, FiniteDimensional ℚ L → F' ≤ L → UnramIn l L → (∀ P ∈ S, Dec P ≤ Gal L) →
    Big L (red T) ∧ ∃ g ∈ Gal L, ‖eps l g + 1‖ < 1 ∧ (red T g).val.trace = 0) →
  ∃ (K E₀ : Fld) (_ : NumberField K) (π : Cusp K (Fin 2)), GalOver F K ∧ F' ≤ K ∧ TR K ∧ ImaginaryQuadratic E₀ ∧
    (∀ P ∈ S, Dec P ≤ Gal (K ⊔ E₀)) ∧ W2 π ∧ AtS ι E₀ π R
def LiftingStepReduction : Prop := UnramifiedLiftingStep → IwahoriLevelBaseChange → SplitAbsorbingFieldTower → RankTwoModularityLifting.AutomaticUnipotence → SplitAutomorphyLiftingStep
def PotentialAutomorphyReduction : Prop := DworkFamily.DworkFamilyNonempty → ExistsAuxiliaryModulusOfOrder → DworkFamilyMonodromyStatement → DworkFibreDeterminant → TwistedDworkCurveStatement → DworkFibreWeights → FermatFibreAutomorphicLargeImage → DworkChangeOfPrime → SplitAutomorphyLiftingStep → G.LgK → G.IntersectionSolubleTotallyReal → ChebotarevDegreeOne₂ → G.ResidualPotentialAutomorphy 24 G.cT
end TotallyRealModularity.D
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt MemPowersMod ActsOnRootsOfUnityByPow GK kc tt rd gn)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx IsDiagonalGL)
noncomputable section
namespace TotallyRealModularity.D.o
variable {k : Type} [Field k]

theorem ent {a b c d : GL (Fin 2) k} (h : a * b = c * d) (i j : Fin 2) :
    a.val i 0 * b.val 0 j + a.val i 1 * b.val 1 j = c.val i 0 * d.val 0 j + c.val i 1 * d.val 1 j := by
  have h' : a.val * b.val = c.val * d.val := by rw [← Units.val_mul, h, Units.val_mul]
  have := congrFun (congrFun h' i) j
  simpa [Matrix.mul_apply, Fin.sum_univ_two] using this

theorem GL2_det_entries_ne_zero (g : GL (Fin 2) k) : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 ≠ 0 := by
  rw [← Matrix.det_fin_two]; exact Matrix.GeneralLinearGroup.det_ne_zero g

theorem tr_conj (a x : GL (Fin 2) k) : (a * x * a⁻¹).val.trace = x.val.trace := by
  rw [Units.val_mul, Matrix.trace_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem det_conj (a x : GL (Fin 2) k) : (a * x * a⁻¹).val.det = x.val.det := by
  rw [Units.val_mul, Matrix.det_mul_comm, ← Units.val_mul, inv_mul_cancel_left]

theorem tr_inv {A : Type} [CommRing A] (g : GL (Fin 2) A) : g.val.det * (g⁻¹).val.trace = g.val.trace := by
  have h : g.val.det • (g⁻¹).val = g.val.adjugate := by
    rw [← Matrix.one_mul (g⁻¹).val, ← smul_mul_assoc, ← Matrix.adjugate_mul, Matrix.mul_assoc, ← Units.val_mul,
      mul_inv_cancel, Units.val_one, Matrix.mul_one]
  rw [← smul_eq_mul, ← Matrix.trace_smul, h, Matrix.adjugate_fin_two, Matrix.trace_fin_two, Matrix.trace_fin_two]
  simp [add_comm]

theorem isMonomialMatrix_of_conj_diagonal {g x : GL (Fin 2) k} {ζ : k} (hx : x.val = !![ζ, 0; 0, ζ⁻¹]) (h1 : ζ ≠ ζ⁻¹) (h2 : ζ + ζ⁻¹ ≠ 0)
    (h : IsMonomialMatrix₂ (g * x * g⁻¹)) : IsMonomialMatrix₂ g := by
  have t := tr_conj g x
  set d := g * x * g⁻¹ with hd
  have e : g * x = d * g := by rw [hd]; group
  rw [Matrix.trace_fin_two, hx, Matrix.trace_fin_two_of] at t
  rcases h with ⟨a, b⟩ | ⟨a, b⟩
  · have e00 := ent e 0 0
    have e01 := ent e 0 1
    have e10 := ent e 1 0
    have e11 := ent e 1 1
    simp [hx, a, b, -mul_eq_mul_right_iff] at e00 e01 e10 e11
    have D := GL2_det_entries_ne_zero g
    have r0 : g.val 0 0 * g.val 0 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.2 h1)
      linear_combination g.val 0 1 * e00 - g.val 0 0 * e01
    have r1 : g.val 1 0 * g.val 1 1 = 0 := by
      apply mul_left_cancel₀ (sub_ne_zero.2 h1)
      linear_combination g.val 1 1 * e10 - g.val 1 0 * e11
    rcases mul_eq_zero.1 r0 with u | u <;> rcases mul_eq_zero.1 r1 with v | v
    · simp [u, v] at D
    · exact Or.inr ⟨u, v⟩
    · exact Or.inl ⟨u, v⟩
    · simp [u, v] at D
  · rw [a, b, add_zero] at t
    exact absurd t.symm h2

theorem anti {φ x y : GL (Fin 2) k} {ζ : k} (hx : x.val = !![ζ, 0; 0, ζ⁻¹]) (hy : y.val = !![ζ⁻¹, 0; 0, ζ])
    (h1 : ζ ≠ ζ⁻¹) (e : φ * x = y * φ) : φ.val 0 0 = 0 ∧ φ.val 1 1 = 0 := by
  have e00 := ent e 0 0
  have e11 := ent e 1 1
  simp [hx, hy, -mul_eq_mul_right_iff] at e00 e11
  constructor <;> apply mul_left_cancel₀ (sub_ne_zero.2 h1)
  · linear_combination e00
  · linear_combination -e11

theorem swap {φ h : GL (Fin 2) k} (a : φ.val 0 0 = 0) (b : φ.val 1 1 = 0) :
    ((φ * h * φ⁻¹).val 1 0 = 0 → h.val 0 1 = 0) ∧ ((φ * h * φ⁻¹).val 0 1 = 0 → h.val 1 0 = 0) := by
  set d := φ * h * φ⁻¹ with hd
  have e : φ * h = d * φ := by rw [hd]; group
  have D := GL2_det_entries_ne_zero φ
  have e00 := ent e 0 0
  have e11 := ent e 1 1
  simp only [a, b, zero_mul, mul_zero, zero_add, add_zero, zero_sub, neg_ne_zero, mul_ne_zero_iff] at e00 e11 D
  exact ⟨fun z => by simpa [z, D.2] using e11, fun z => by simpa [z, D.1] using e00⟩

def sl (a b c d : k) (h : a * d - b * c = 1) : GL (Fin 2) k :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by rw [Matrix.det_fin_two_of, h]; exact one_ne_zero)
theorem sl_val (a b c d : k) (h) : (sl a b c d h).val = !![a, b; c, d] := rfl
theorem sl_det (a b c d : k) (h) : (sl a b c d h).val.det = 1 := by rw [sl_val, Matrix.det_fin_two_of, h]
def up (b : k) : GL (Fin 2) k := sl 1 b 0 1 (by simp)
def lo (c : k) : GL (Fin 2) k := sl 1 0 c 1 (by simp)

variable (k) in
def FrobeniusFixedSubfield₃ (p f : ℕ) [Fact p.Prime] [CharP k p] : Subfield k := RingHom.eqLocusField (iterateFrobenius k p f) (RingHom.id k)
variable {p f : ℕ} [Fact p.Prime] [CharP k p]
theorem mem_frobeniusFixedSubfield₃ {x : k} : x ∈ FrobeniusFixedSubfield₃ k p f ↔ x ^ p ^ f = x := Iff.rfl
theorem sl_rat {a b c d : k} (h) (ha : a ∈ FrobeniusFixedSubfield₃ k p f) (hb : b ∈ FrobeniusFixedSubfield₃ k p f) (hc : c ∈ FrobeniusFixedSubfield₃ k p f) (hd : d ∈ FrobeniusFixedSubfield₃ k p f) :
    HasFrobeniusFixedEntries (p ^ f) (sl a b c d h) := fun i j => by
  fin_cases i <;> fin_cases j <;> simpa [sl_val, ← mem_frobeniusFixedSubfield₃]

theorem n23 (h5 : 5 ≤ p) : (2 : k) ≠ 0 ∧ (3 : k) ≠ 0 := by
  constructor
  · intro e
    have := Nat.le_of_dvd two_pos ((CharP.cast_eq_zero_iff k p 2).1 (by exact_mod_cast e)); omega
  · intro e
    have := Nat.le_of_dvd three_pos ((CharP.cast_eq_zero_iff k p 3).1 (by exact_mod_cast e)); omega

theorem perf (h5 : 5 ≤ p) (S : Subgroup (GL (Fin 2) k)) (h : ∀ a b : GL (Fin 2) k, HasFrobeniusFixedEntries (p ^ f) a → a.val.det = 1 →
    HasFrobeniusFixedEntries (p ^ f) b → b.val.det = 1 → a * b * a⁻¹ * b⁻¹ ∈ S) (s : GL (Fin 2) k) (hs : HasFrobeniusFixedEntries (p ^ f) s) (ds : s.val.det = 1) :
    s ∈ S := by
  obtain ⟨n2, n3⟩ := n23 (k := k) h5
  have m2 : (2 : k) ∈ FrobeniusFixedSubfield₃ k p f := ofNat_mem _ 2
  have m3 : (3 : k) ∈ FrobeniusFixedSubfield₃ k p f := ofNat_mem _ 3
  have m0 := (FrobeniusFixedSubfield₃ k p f).zero_mem
  have m1 := (FrobeniusFixedSubfield₃ k p f).one_mem
  have U : ∀ b ∈ FrobeniusFixedSubfield₃ k p f, up b ∈ S := fun b hb => by
    have := h (sl 2 0 0 2⁻¹ (by simp [n2])) (up (b / 3)) (sl_rat _ m2 m0 m0 (inv_mem m2)) (sl_det ..)
      (sl_rat _ m1 (div_mem hb m3) m0 m1) (sl_det ..)
    convert this using 1
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up, sl_val, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; ring
  have L : ∀ b ∈ FrobeniusFixedSubfield₃ k p f, lo b ∈ S := fun b hb => by
    have := h (sl 2⁻¹ 0 0 2 (by simp [n2])) (lo (b / 3)) (sl_rat _ (inv_mem m2) m0 m0 m2) (sl_det ..)
      (sl_rat _ m1 m0 (div_mem hb m3) m1) (sl_det ..)
    convert this using 1
    rw [eq_mul_inv_iff_mul_eq, eq_mul_inv_iff_mul_eq]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [lo, sl_val, Matrix.mul_apply, Fin.sum_univ_two]
    field_simp; ring
  have key : ∀ s : GL (Fin 2) k, s.val 0 0 ∈ FrobeniusFixedSubfield₃ k p f → s.val 1 0 ∈ FrobeniusFixedSubfield₃ k p f → s.val 1 1 ∈ FrobeniusFixedSubfield₃ k p f → s.val.det = 1 →
      s.val 1 0 ≠ 0 → s ∈ S := fun s a c d ds c0 => by
    have := mul_mem (mul_mem (U _ (div_mem (sub_mem a m1) c)) (L _ c)) (U _ (div_mem (sub_mem d m1) c))
    convert this using 1
    rw [Matrix.det_fin_two] at ds
    ext i j
    fin_cases i <;> fin_cases j <;> simp [up, lo, sl_val, Matrix.mul_apply, Fin.sum_univ_two] <;> field_simp
    · ring
    · linear_combination -ds
    · ring
  by_cases c0 : s.val 1 0 = 0
  · have D := GL2_det_entries_ne_zero s
    have v : ∀ i, (s * lo 1).val i 0 = s.val i 0 + s.val i 1 ∧ (s * lo 1).val i 1 = s.val i 1 := fun i => by
      simp [lo, sl_val, Matrix.mul_apply, Fin.sum_univ_two]
    have := key (s * lo 1) (by rw [(v 0).1]; exact add_mem (hs 0 0) (hs 0 1))
      (by rw [(v 1).1]; exact add_mem (hs 1 0) (hs 1 1)) (by rw [(v 1).2]; exact hs 1 1)
      (by rw [Units.val_mul, Matrix.det_mul, ds, lo, sl_det, one_mul])
      (by rw [(v 1).1, c0, zero_add]; intro z; simp [z, c0] at D)
    exact (S.mul_mem_cancel_right (L 1 m1)).1 this
  · exact key s (hs 0 0) (hs 1 0) (hs 1 1) ds c0

theorem four (h5 : 5 ≤ p) (A : GL (Fin 2) k) (T : AddSubgroup k) (h : ∀ s : GL (Fin 2) k, HasFrobeniusFixedEntries (p ^ f) s → s.val.det = 1 →
    s.val.trace ≠ 0 → (A * s).val.trace ∈ T) (i j : Fin 2) : A.val i j ∈ T := by
  obtain ⟨n2, n3⟩ := n23 (k := k) h5
  have m0 := (FrobeniusFixedSubfield₃ k p f).zero_mem
  have m1 := (FrobeniusFixedSubfield₃ k p f).one_mem
  have o2 : (1 + 1 : k) ≠ 0 := by rwa [one_add_one_eq_two]
  have t1 := h (up 0) (sl_rat _ m1 m0 m0 m1) (sl_det ..) (by simpa [up, sl_val] using o2)
  have t2 := h (up 1) (sl_rat _ m1 m1 m0 m1) (sl_det ..) (by simpa [up, sl_val] using o2)
  have t3 := h (lo 1) (sl_rat _ m1 m0 m1 m1) (sl_det ..) (by simpa [lo, sl_val] using o2)
  have t4 := h (sl (1 + 1) 1 1 1 (by simp)) (sl_rat _ (add_mem m1 m1) m1 m1 m1) (sl_det ..)
    (by rw [sl_val, Matrix.trace_fin_two_of]; norm_num; exact n3)
  simp only [up, lo, sl_val, Units.val_mul, Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two] at t1 t2 t3 t4
  simp at t1 t2 t3 t4
  have a : A.val 0 0 ∈ T := by convert add_mem (sub_mem (sub_mem t4 t2) t3) (sub_mem t1 (zero_mem T)) using 1; ring
  fin_cases i <;> fin_cases j
  · exact a
  · convert sub_mem t3 t1 using 1; simp
  · convert sub_mem t2 t1 using 1; simp
  · convert sub_mem t1 a using 1; simp

end TotallyRealModularity.D.o
end
end
section
open scoped Matrix Pointwise Classical
open CharactersWithLocalConditions AutomorphyLiftingStatement LocalLiftingRing IsLocalRing NumberField Polynomial
open EllipticTateModule (IsOpenKernelHom IsComplexConjugation₄ IsValuationRingOf SplC)
open DworkFamily (Par₂ Jac Fam K0 ScalesParameterByRootOfUnity Geo Over cnt MemPowersMod ActsOnRootsOfUnityByPow GK kc tt rd gn)
open DworkFamily.M (HasFrobeniusFixedEntries IsAdaptedBasisAtZero om rs chr FQx IsDiagonalGL)
noncomputable section
namespace TotallyRealModularity.D.o
open DworkFamily.M.MonodromyDecompositionGroup (constant_mul₂ constant_one₂ constant_pow mul_ap ap_inv inv_ap pow_val PowerParameterSubfield alg)
open DworkFamily (Kb)
variable {N n u : ℕ}
lemma u_pow (P : Par₂ N n u) : (u : ZMod N) ^ n = 1 := by
  have := pow_orderOf_eq_one (u : ZMod N)
  rwa [P.ord] at this

lemma inA_one (P : Par₂ N n u) : MemPowersMod N n u 1 := ⟨0, P.np.pos, by simp⟩

lemma inA_mul (P : Par₂ N n u) {a b : ZMod N} (ha : MemPowersMod N n u a) (hb : MemPowersMod N n u b) :
    MemPowersMod N n u (a * b) := by
  obtain ⟨i, -, rfl⟩ := ha
  obtain ⟨j, -, rfl⟩ := hb
  refine ⟨(i + j) % n, Nat.mod_lt _ P.np.pos, ?_⟩
  rw [← pow_add, ← P.ord, pow_mod_orderOf]

lemma inA_exists_inv (P : Par₂ N n u) {a : ZMod N} (ha : MemPowersMod N n u a) :
    ∃ b, MemPowersMod N n u b ∧ a * b = 1 := by
  obtain ⟨i, hi, rfl⟩ := ha
  refine ⟨(u : ZMod N) ^ (n - i), ⟨(n - i) % n, Nat.mod_lt _ P.np.pos, ?_⟩, ?_⟩
  · rw [← P.ord, pow_mod_orderOf]
  · rw [← pow_add, Nat.add_sub_cancel' hi.le, u_pow P]

lemma cyclotomicExponent_one (P : Par₂ N n u) : ActsOnRootsOfUnityByPow N 1 1 := fun z _ => by
  haveI : Fact (1 < N) := ⟨by have := P.three; omega⟩
  rw [ZMod.val_one, pow_one]; rfl

lemma cyclotomicExponent_mul (P : Par₂ N n u) {σ τ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (k : ActsOnRootsOfUnityByPow N τ b) :
    ActsOnRootsOfUnityByPow N (σ * τ) (a * b) := fun z hz => by
  have : 0 < N := by have := P.three; omega
  show σ (τ z) = _
  rw [k z hz, map_pow, h z hz, pow_val hz a b this]

lemma cyclotomicExponent_inv (P : Par₂ N n u) {σ : G} {a b : ZMod N} (h : ActsOnRootsOfUnityByPow N σ a) (hb : a * b = 1) :
    ActsOnRootsOfUnityByPow N σ⁻¹ b := fun z hz => by
  have h0 : 0 < N := by have := P.three; omega
  have h1 : z ^ (1 : ZMod N).val = z := (cyclotomicExponent_one P z hz).symm
  apply σ.injective
  have e : σ (σ⁻¹ z) = z := σ.apply_symm_apply z
  rw [e, map_pow, h z hz, ← pow_val hz a b h0, hb, h1]

variable (N n u) in
def G0 (P : Par₂ N n u) : Subgroup GK where
  carrier := {g | ScalesParameterByRootOfUnity N n u g}
  one_mem' := ⟨1, 1, 1, fun _ => rfl, inA_one P, cyclotomicExponent_one P, one_pow _, by rw [constant_one₂, one_mul]; rfl⟩
  mul_mem' := by
    rintro g h ⟨σ, a, z, hσ, ha, hO, hz, ht⟩ ⟨σ', a', z', hσ', ha', hO', hz', ht'⟩
    refine ⟨σ * σ', a * a', σ z' * z, fun x => ?_, inA_mul P ha ha', cyclotomicExponent_mul P hO hO', ?_, ?_⟩
    · rw [mul_ap, hσ', hσ]; rfl
    · rw [mul_pow, ← map_pow, hz', hz, map_one, one_mul]
    · rw [mul_ap, ht', map_mul, ht, hσ, constant_mul₂, mul_assoc]
  inv_mem' := by
    rintro g ⟨σ, a, z, hσ, ha, hO, hz, ht⟩
    obtain ⟨b, hb, hab⟩ := inA_exists_inv P ha
    have hz0 : z ≠ 0 := by
      rintro rfl
      have : 0 < N := by have := P.three; omega
      simp [this.ne'] at hz
    have ho : Over g⁻¹ σ⁻¹ := fun x => by
      have e : σ (σ⁻¹ x) = x := σ.apply_symm_apply x
      conv_lhs => rw [← e, ← hσ]
      exact inv_ap g _
    refine ⟨σ⁻¹, b, σ⁻¹ z⁻¹, ho, hb, cyclotomicExponent_inv P hO hab, ?_, ?_⟩
    · rw [← map_pow, inv_pow, hz, inv_one, map_one]
    · have e : σ (σ⁻¹ z⁻¹) = z⁻¹ := σ.apply_symm_apply _
      apply g.injective
      rw [ap_inv, map_mul, hσ, e, ht, ← mul_assoc, ← constant_mul₂, inv_mul_cancel₀ hz0, constant_one₂, one_mul]

lemma geo_g0 (P : Par₂ N n u) {g : GK} (h : Geo g) : g ∈ G0 N n u P :=
  ⟨1, 1, 1, h.1, inA_one P, cyclotomicExponent_one P, one_pow _, by rw [constant_one₂, one_mul]; exact h.2⟩

lemma apply_tt_pow_of_mem_G0 (P : Par₂ N n u) {g : GK} (hg : g ∈ G0 N n u P) : g (tt ^ N) = tt ^ N := by
  obtain ⟨σ, a, z, hσ, -, -, hz, ht⟩ := hg
  rw [map_pow, ht, mul_pow, ← constant_pow, hz, constant_one₂, one_mul]

lemma apply_eq_self_of_mem_Fx (P : Par₂ N n u) {g : GK} (hg : g ∈ G0 N n u P) {w : Kb} (hw : w ∈ PowerParameterSubfield N) : g w = w := by
  have : PowerParameterSubfield N ≤ RingHom.eqLocusField (g : Kb →+* Kb) (RingHom.id Kb) :=
    Subfield.closure_le.2 (by rintro _ rfl; exact apply_tt_pow_of_mem_G0 P hg)
  exact this hw

lemma orbit (P : Par₂ N n u) (y : Kb) : ∃ O : Set Kb, O.Finite ∧ ∀ g ∈ G0 N n u P, g y ∈ O := by
  have hN : 0 < N := by have := P.three; omega
  have := alg (N := N) hN
  set q := minpoly (PowerParameterSubfield N) y with hq
  have q0 : q ≠ 0 := minpoly.ne_zero (Algebra.IsIntegral.isIntegral y)
  refine ⟨q.rootSet Kb, q.rootSet_finite Kb, fun g hg => ?_⟩
  rw [Polynomial.mem_rootSet]
  refine ⟨q0, ?_⟩
  have e : (g : Kb →+* Kb).comp (algebraMap (PowerParameterSubfield N) Kb) = algebraMap (PowerParameterSubfield N) Kb := by
    ext w
    exact apply_eq_self_of_mem_Fx P hg w.2
  have h1 := Polynomial.hom_eval₂ q (algebraMap (PowerParameterSubfield N) Kb) (g : Kb →+* Kb) y
  rw [e] at h1
  rw [aeval_def]
  have h2 : eval₂ (algebraMap (PowerParameterSubfield N) Kb) y q = 0 := minpoly.aeval _ _
  rw [h2, map_zero] at h1
  exact h1.symm

variable {p : ℕ} [Fact p.Prime] {j : Qb →+* Ql p} {J : Jac p j}

def rr (P : Par₂ N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    G0 N n u P →* GL (Fin n) (kl p) :=
  MonoidHom.mk' (fun g => X⁻¹ * F.rhob g.1 * X) fun a b => by
    rw [show ((a * b : G0 N n u P) : GK) = a.1 * b.1 from rfl, F.mul _ _ a.2 b.2]
    group

lemma conjResidualRep_apply₃ (P : Par₂ N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) (g : G0 N n u P) :
    rr P F X g = X⁻¹ * F.rhob g.1 * X := rfl

lemma fin_range (P : Par₂ N n u) (F : Fam N n u p j J) (X : GL (Fin n) (kl p)) :
    Finite (rr P F X).range := by
  obtain ⟨S, hS⟩ := F.cont
  choose O hOf hO using fun y => orbit P y
  let A : Set (S → Kb) := Set.pi Set.univ fun y => O y.1
  have hA : A.Finite := Set.Finite.pi fun y => hOf y.1
  have := hA.to_subtype
  let ψ : (rr P F X).range → A := fun r => ⟨fun y => (r.2.choose).1 y.1, fun y _ => hO _ _ (r.2.choose).2⟩
  refine Finite.of_injective ψ fun r r' e => ?_
  have h1 := r.2.choose_spec
  have h2 := r'.2.choose_spec
  apply Subtype.ext
  rw [← h1, ← h2, conjResidualRep_apply₃, conjResidualRep_apply₃, hS _ _ r.2.choose.2 r'.2.choose.2 fun y hy =>
    congrFun (congrArg Subtype.val e) ⟨y, hy⟩]


def C0 (P : Par₂ N n u) : Subgroup (G0 N n u P) where
  carrier := {g | Over g.1 1}
  one_mem' _ := rfl
  mul_mem' {g h} h1 h3 x := by
    show g.1 (h.1 _) = _
    rw [h3, h1]; rfl
  inv_mem' {g} h1 x := by
    show g.1⁻¹ _ = _
    have : g.1 (kc x) = kc x := h1 x
    conv_lhs => rw [← this]
    exact inv_ap _ _

theorem c0_conj (P : Par₂ N n u) (g : G0 N n u P) {h : G0 N n u P} (h1 : h ∈ C0 P) : g * h * g⁻¹ ∈ C0 P := fun x => by
  obtain ⟨σ', a', z', hσ', -⟩ := (g⁻¹).2
  have ho : ∀ x, (h.1 (kc x)) = kc x := h1
  show g.1 (h.1 (g⁻¹.1 _)) = _
  rw [hσ', ho, ← hσ']; exact ap_inv g.1 _

def GeometricSubgroup₃ (P : Par₂ N n u) : Subgroup (G0 N n u P) where
  carrier := {g | Geo g.1}
  one_mem' := ⟨fun _ => rfl, rfl⟩
  mul_mem' {g h} a b := ⟨(C0 P).mul_mem a.1 b.1, by
    show g.1 (h.1 _) = _
    rw [b.2, a.2]⟩
  inv_mem' {g} a := ⟨(C0 P).inv_mem a.1, by
    show g.1⁻¹ _ = _
    conv_lhs => rw [← a.2]
    exact inv_ap _ _⟩

theorem comm_ge (P : Par₂ N n u) {g h : G0 N n u P} (a : g ∈ C0 P) (b : h ∈ C0 P) : g * h * g⁻¹ * h⁻¹ ∈ GeometricSubgroup₃ P := by
  refine ⟨(C0 P).mul_mem (c0_conj P g b) ((C0 P).inv_mem b), ?_⟩
  obtain ⟨_, _, z, -, -, -, zN, hz⟩ := g.2
  obtain ⟨_, _, w, -, -, -, wN, hw⟩ := h.2
  have a' : ∀ x, (g.1 (kc x)) = kc x := a
  have b' : ∀ x, (h.1 (kc x)) = kc x := b
  have e : g.1 (h.1 tt) = h.1 (g.1 tt) := by rw [hz, hw, map_mul, map_mul, a', b', hz, hw]; ring
  have e2 : ∀ y, (g * h * g⁻¹ * h⁻¹).1 (h.1 (g.1 y)) = g.1 (h.1 y) := fun y => by
    show g.1 (h.1 (g.1⁻¹ (h.1⁻¹ _))) = _
    rw [inv_ap, inv_ap]
  have e3 := e2 tt
  have f : ∀ x, (g * h * g⁻¹ * h⁻¹).1 (kc x) = kc x := (C0 P).mul_mem (c0_conj P g b) ((C0 P).inv_mem b)
  have n0 : h.1 (g.1 tt) = kc (z * w) * tt := by rw [hz, map_mul, b', hw, constant_mul₂, mul_assoc]
  have n1 : kc (z * w) ≠ 0 := fun z0 => by
    have : kc ((z * w) ^ N) = 0 := by rw [constant_pow, z0, zero_pow (by have := P.three; omega)]
    rw [mul_pow, zN, wN, mul_one, constant_one₂] at this
    exact one_ne_zero this
  rw [e, n0, map_mul, f] at e3
  exact mul_left_cancel₀ n1 e3

end TotallyRealModularity.D.o
end
end
section
open scoped Classical
open DworkFamily.M (HasFrobeniusFixedEntries)
noncomputable section
namespace TotallyRealModularity.D.k
variable {k : Type} [Field k]
theorem isMatrixGroupRelation_of_det_trace (H : Subgroup (GL (Fin 2) k)) [Finite H] (F : Subfield k) {ζ : k} {x : GL (Fin 2) k}
    (hx : x.val = !![ζ, 0; 0, ζ⁻¹]) (hxH : x ∈ H) (hH : ∀ h ∈ H, h.val.det = 1 ∧ h.val.trace ∈ F) :
    Rl (fun a b c d => ∃ h ∈ H, h.val = !![a, b; c, d]) F ζ where
  mul := fun ⟨g, hg, e⟩ ⟨g', hg', e'⟩ => ⟨g * g', mul_mem hg hg', by rw [Units.val_mul, e, e', Matrix.mul_fin_two]⟩
  inv := fun ⟨g, hg, e⟩ => ⟨g⁻¹, inv_mem hg, by
    rw [Matrix.coe_units_inv, Matrix.inv_def, (hH g hg).1, e, Matrix.adjugate_fin_two_of]; simp⟩
  det := fun ⟨g, hg, e⟩ => by simpa [e] using (hH g hg).1
  tr := fun ⟨g, hg, e⟩ => by simpa [e] using (hH g hg).2
  x := ⟨x, hxH, hx⟩
  fin := ⟨Set.range (fun h : H => h.1.val 0 1) ∪ Set.range (fun h : H => h.1.val 1 0),
    (Set.finite_range _).union (Set.finite_range _), fun ⟨g, hg, e⟩ =>
      ⟨Or.inl ⟨⟨g, hg⟩, by simp [e]⟩, Or.inr ⟨⟨g, hg⟩, by simp [e]⟩⟩⟩
theorem conj_mem (H : Subgroup (GL (Fin 2) k)) {β : k} (h0 : β ≠ 0) (P : GL (Fin 2) k → Prop)
    (h : ∀ s, P s → ∃ g ∈ H, g.val = !![s.val 0 0, β * s.val 0 1; s.val 1 0 / β, s.val 1 1]) :
    ∃ Y : GL (Fin 2) k, ∀ s, P s → Y * s * Y⁻¹ ∈ H := by
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![β, 0; 0, 1] (by simpa using h0), fun s hs => ?_⟩
  obtain ⟨g, hg, e⟩ := h s hs
  convert hg using 1
  rw [mul_inv_eq_iff_eq_mul]
  ext i j
  rw [Units.val_mul, Units.val_mul, e]
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, mul_comm, mul_div_cancel₀ _ h0]
end TotallyRealModularity.D.k
namespace TotallyRealModularity.D
open k
theorem dk2 : DicksonWithDiagonalElement := by
  intro p f N k _ _ _ H x ζ hp h5 _ hodd hN ho hz hx hxH hH
  by_cases hT : ∀ h ∈ H, h.val 1 0 = 0 ↔ h.val 0 1 = 0
  · exact Or.inr (Or.inr (Or.inl (caseB H hp h5 hodd hN ho.2.2 hz hx hxH hT)))
  rw [or_iff_not_imp_left]; intro n1
  rw [or_iff_not_imp_left]; intro n2
  right
  push Not at n1 n2
  obtain ⟨g1, m1, c1⟩ := n1
  obtain ⟨g2, m2, c2⟩ := n2
  have := Fact.mk hp
  let F : Subfield k := (iterateFrobenius k p f).eqLocusField (RingHom.id k)
  have hF : ∀ r, r ∈ F ↔ r ^ p ^ f = r := fun r => Iff.rfl
  have hR := isMatrixGroupRelation_of_det_trace H F hx hxH hH
  have key : ∃ β : k, β ≠ 0 ∧ ∀ s : GL (Fin 2) k, HasFrobeniusFixedEntries (p ^ f) s ∧ s.val.det = 1 →
      ∃ g ∈ H, g.val = !![s.val 0 0, β * s.val 0 1; s.val 1 0 / β, s.val 1 1] := by
    push Not at hT
    obtain ⟨g, hg, ⟨e1, e2⟩ | ⟨e1, e2⟩⟩ := hT
    · obtain ⟨β, b0, hb⟩ := hR.caseA hp hz hodd hN ho.1 hF ⟨g, hg, e1 ▸ Matrix.eta_fin_two g.val⟩ e2
        ⟨g1, m1, Matrix.eta_fin_two g1.val⟩ c1
      exact ⟨β, b0, fun s hs => hb _ (hs.1 0 0) _ (hs.1 0 1) _ (hs.1 1 0) _ (hs.1 1 1) (by rw [← hs.2, Matrix.det_fin_two])⟩
    · obtain ⟨β, b0, hb⟩ := hR.swap.caseA hp hz hodd hN ho.1 hF ⟨g, hg, e2 ▸ Matrix.eta_fin_two g.val⟩ e1
        ⟨g2, m2, Matrix.eta_fin_two g2.val⟩ c2
      refine ⟨β⁻¹, inv_ne_zero b0, fun s hs => ?_⟩
      have := hb _ (hs.1 1 1) _ (hs.1 1 0) _ (hs.1 0 1) _ (hs.1 0 0) (by rw [← hs.2, Matrix.det_fin_two]; ring)
      rwa [div_inv_eq_mul, mul_comm _ β, ← div_eq_inv_mul]
  obtain ⟨β, b0, hb⟩ := key
  obtain ⟨Y, hY⟩ := conj_mem H b0 _ hb
  exact ⟨Y, fun s h1 h2 => hY s ⟨h1, h2⟩⟩
end TotallyRealModularity.D
end
end
section
open CharactersWithLocalConditions AutomorphyLiftingStatement
open EllipticTateModule (IsOpenKernelHom)
namespace TotallyRealModularity.D
def LargeImageCriterion : Prop := ∀ (l : ℕ) [Fact l.Prime] (H : Subgroup G) (ρb : Rep 2 (kl l)) (Y : GL (Fin 2) (kl l)), 7 ≤ l → IsHom H ρb →
  (ρb '' H).Finite → (∀ s : GL (Fin 2) (kl l), s.val.det = 1 → (∀ i j, s.val i j ∈ (⊥ : Subfield (kl l))) →
    ∃ g ∈ H, Y⁻¹ * ρb g * Y = s) → ∃ k₀ Y', G.HasLargeImage₂ H ρb k₀ Y'
end TotallyRealModularity.D
end
section
set_option linter.unusedSectionVars false
open scoped Classical OnePoint
open OnePoint Finset
noncomputable section
namespace TotallyRealModularity.D.h
open k
theorem wild {Γ X : Type} [Group Γ] [Fintype Γ] [MulAction Γ X] (h : Two Γ X) (P : X) (hb : 3 ≤ cb Γ P)
    (hn : 1 < #(OrbitFinset Γ P)) : #(OrbitFinset Γ P) = cb Γ P + 2 := by
  obtain ⟨Y, hY, hY1, hY2⟩ := total h
  have ab : cb Γ P ≤ ca Γ P := card_le_card fun g hg => by
    simp only [mem_filter, mem_univ, true_and] at hg ⊢; exact ⟨hg.1, hg.2.1⟩
  have r1 := hY.rem (hY1 P (by omega))
  have g1 := hY.diff P
  have oP := card_Ob_mul_ca_add_one (G := Γ) P
  have n1 := Nat.mul_le_mul_left #(OrbitFinset Γ P) hb
  have n2 := Nat.mul_le_mul_left #(OrbitFinset Γ P) ab
  rw [mul_add, mul_one] at oP
  obtain ⟨R, hR⟩ : ∃ R, R ∈ Y \ OrbitFinset Γ P := nonempty_iff_ne_empty.2 fun e => by
    have : StabilizerWeightSum Γ (Y \ OrbitFinset Γ P) = 0 := by rw [e]; rfl
    omega
  have r2 := g1.rem hR
  have r3 := (g1.diff R).big'
  have r4 := half (g1.2 R hR)
  have oR := card_Ob_mul_ca_add_one (G := Γ) R
  have c0 : cb Γ R = 0 := by
    by_contra hc
    have := Nat.mul_le_mul_left #(OrbitFinset Γ R) (Nat.one_le_iff_ne_zero.2 hc); omega
  rw [c0] at r2
  have hs := orb_size h P
  generalize #(OrbitFinset Γ P) = n at *
  generalize #(OrbitFinset Γ R) = m at *
  generalize ca Γ R + 1 = e at *
  generalize ca Γ P = a at *
  generalize cb Γ P = c at *
  obtain ⟨b, rfl⟩ : ∃ b, c = b + 1 := ⟨c - 1, by omega⟩
  have hm : m = 2 + n * b := by rw [mul_add, mul_one] at r1 n1 n2; omega
  have e1 : 2 * e + n * (b * e) = n * (a + 1) := by rw [mul_add, mul_one, oP, ← oR, hm]; ring
  have e0 : 0 < e := Nat.pos_of_ne_zero fun e0 => by rw [e0] at oR; omega
  have e2 : n ≤ 2 * e := Nat.le_of_dvd (by omega) ((Nat.dvd_add_left (dvd_mul_right n _)).1 (e1 ▸ dvd_mul_right _ _))
  have e3 : b * e < a + 1 := Nat.lt_of_mul_lt_mul_left (a := n) (by omega)
  have e4 := Nat.mul_le_mul_right e (show 2 ≤ b by omega)
  omega
variable {k : Type} [Field k]
theorem hua (h2 : (2 : k) ≠ 0) (T : AddSubgroup k) (h1 : (1 : k) ∈ T) (hi : ∀ t ∈ T, t⁻¹ ∈ T) :
    ∃ F : Subfield k, ∀ t, t ∈ F ↔ t ∈ T := by
  have sq : ∀ t ∈ T, t * t ∈ T := fun t ht => by
    by_cases e : t = 0 ∨ t - 1 = 0
    · rcases e with e | e
      · simp [e]
      · simpa [sub_eq_zero.1 e] using h1
    push Not at e
    obtain ⟨e, e'⟩ := e
    convert add_mem (hi _ (sub_mem (hi _ (sub_mem ht h1)) (hi _ ht))) ht using 1
    field_simp; ring
  have hf : ∀ t ∈ T, t / 2 ∈ T := fun t ht => by
    convert hi _ (add_mem (hi _ ht) (hi _ ht)) using 1
    rw [← two_mul, mul_inv, inv_inv, div_eq_inv_mul]
  refine ⟨{ T with one_mem' := h1, inv_mem' := hi, mul_mem' := fun {a b} ha hb => ?_ }, fun _ => Iff.rfl⟩
  change a * b ∈ T
  convert hf _ (sub_mem (sub_mem (sq _ (add_mem ha hb)) (sq _ ha)) (sq _ hb)) using 1
  field_simp; ring
def MatrixEntriesMem (H : Subgroup (GL (Fin 2) k)) (a b c d : k) : Prop := ∃ h ∈ H, h.val = !![a, b; c, d]
variable {H : Subgroup (GL (Fin 2) k)} {F : Subfield k}
theorem MatrixEntriesMem.mul {a b c d a' b' c' d' : k} : MatrixEntriesMem H a b c d → MatrixEntriesMem H a' b' c' d' →
    MatrixEntriesMem H (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') :=
  fun ⟨g, hg, e⟩ ⟨g', hg', e'⟩ => ⟨g * g', mul_mem hg hg', by rw [Units.val_mul, e, e', Matrix.mul_fin_two]⟩
theorem MatrixEntriesMem.inv {a b c d : k} : MatrixEntriesMem H a b c d →
    MatrixEntriesMem H (d / (a * d - b * c)) (-b / (a * d - b * c)) (-c / (a * d - b * c)) (a / (a * d - b * c)) :=
  fun ⟨g, hg, e⟩ => ⟨g⁻¹, inv_mem hg, by
    rw [Matrix.coe_units_inv, Matrix.inv_def, e, Matrix.adjugate_fin_two_of]; simp [div_eq_inv_mul]⟩
theorem gen_sl (w : MatrixEntriesMem H 0 (-1) 1 0) (hU : ∀ t ∈ F, MatrixEntriesMem H 1 t 0 1) {a b c d : k} (ha : a ∈ F) (hb : b ∈ F) (hc : c ∈ F)
    (hd : d ∈ F) (e : a * d - b * c = 1) : MatrixEntriesMem H a b c d := by
  have hL : ∀ t ∈ F, MatrixEntriesMem H 1 0 t 1 := fun t ht => by simpa using (w.mul (hU _ (neg_mem ht))).mul w.inv
  have key : ∀ a b c d : k, a ∈ F → c ∈ F → d ∈ F → a * d - b * c = 1 → c ≠ 0 → MatrixEntriesMem H a b c d := by
    intro a b c d ha hc hd e c0
    convert ((hU _ (div_mem (sub_mem ha (one_mem F)) hc)).mul (hL _ hc)).mul (hU _ (div_mem (sub_mem hd (one_mem F)) hc))
      using 1 <;> field_simp <;> grind
  by_cases c0 : c = 0
  · subst c0
    have a0 : a ≠ 0 := fun e0 => by simp [e0] at e
    convert (hL _ (neg_mem (one_mem F))).mul (key a b a (b + d) ha ha (add_mem hb hd) (by grind) a0) using 1 <;> ring
  · exact key _ _ _ _ ha hc hd e c0
theorem unip (h2 : (2 : k) ≠ 0) (x : MatrixEntriesMem H 2 0 0 2⁻¹) {g : GL (Fin 2) k} (hg : g ∈ H) {t : k} (ht : IsTranslationBy (ph k g) t) :
    MatrixEntriesMem H 1 (3 * t) 0 1 := by
  have c0 : g 1 0 = 0 := smul_infty_eq_self_iff.1 ht.1
  have d0 := d_ne g c0
  have e0 : g • ((0 : k) : OnePoint k) = _ := ht.2 0
  have e1 : g • ((1 : k) : OnePoint k) = _ := ht.2 1
  rw [smul_some_eq_ite] at e0 e1
  simp only [c0, zero_add, d0, if_false, coe_eq_coe, mul_zero, mul_one, div_eq_iff d0] at e0 e1
  have m : MatrixEntriesMem H (g 1 1) (t * g 1 1) 0 (g 1 1) := ⟨g, hg, (Matrix.eta_fin_two g.val).trans (by
    rw [c0, e0, show g.val 0 0 = g 1 1 by linear_combination e1 - e0])⟩
  convert ((x.mul m).mul x.inv).mul m.inv using 1 <;> simp only [mul_zero, zero_mul, sub_zero] <;> field_simp <;> ring
def IsProjectivePointOver (F : Subfield k) (u v : k) : Prop := ∃ c, ∃ x ∈ F, ∃ y ∈ F, u = c * x ∧ v = c * y
theorem pj_of_ratio_mem {u v : k} (h : ∀ z : k, (if v = 0 then ∞ else ((u / v : k) : OnePoint k)) = z → z ∈ F) : IsProjectivePointOver F u v := by
  by_cases e : v = 0
  · exact ⟨u, 1, one_mem _, 0, zero_mem _, by simp, by simp [e]⟩
  · exact ⟨v, u / v, h _ (if_neg e), 1, one_mem _, by field_simp, by simp⟩
theorem cramer {a b c d : k} (h0 : a * d - b * c ≠ 0) (h1 : IsProjectivePointOver F a c) (h2 : IsProjectivePointOver F b d) (h3 : IsProjectivePointOver F (a + b) (c + d)) :
    ∃ e, e ≠ 0 ∧ a / e ∈ F ∧ b / e ∈ F ∧ c / e ∈ F ∧ d / e ∈ F := by
  obtain ⟨l, a, ha, c, hc, rfl, rfl⟩ := h1
  obtain ⟨m, b, hb, d, hd, rfl, rfl⟩ := h2
  obtain ⟨n, x, hx, y, hy, e1, e2⟩ := h3
  have D : a * d - b * c ≠ 0 := fun e => h0 (by linear_combination l * m * e)
  have n0 : n ≠ 0 := fun e => h0 (by subst e; linear_combination m * d * e1 - m * b * e2)
  have hD := sub_mem (mul_mem ha hd) (mul_mem hb hc)
  have hl : l / n ∈ F := by
    convert div_mem (sub_mem (mul_mem hx hd) (mul_mem hy hb)) hD using 1
    rw [div_eq_div_iff n0 D]; linear_combination d * e1 - b * e2
  have hm : m / n ∈ F := by
    convert div_mem (sub_mem (mul_mem ha hy) (mul_mem hc hx)) hD using 1
    rw [div_eq_div_iff n0 D]; linear_combination a * e2 - c * e1
  simp only [mul_div_right_comm]
  exact ⟨n, n0, mul_mem hl ha, mul_mem hm hb, mul_mem hl hc, mul_mem hm hd⟩
theorem core {p : ℕ} [IsAlgClosed k] [CharP k p] (hp : p.Prime) (h5 : 5 ≤ p) [Finite H]
    (hS : ∀ a b c d : k, a ∈ (⊥ : Subfield k) → b ∈ (⊥ : Subfield k) → c ∈ (⊥ : Subfield k) → d ∈ (⊥ : Subfield k) →
      a * d - b * c = 1 → MatrixEntriesMem H a b c d) :
    ∃ F : Subfield k, Finite F ∧ (∀ a b c d : k, a ∈ F → b ∈ F → c ∈ F → d ∈ F → a * d - b * c = 1 → MatrixEntriesMem H a b c d) ∧
      ∀ g ∈ H, ∃ e, e ≠ 0 ∧ ∀ i j, g.val i j / e ∈ F := by
  have : Finite (H.map (ph k)) := Finite.of_surjective _ ((ph k).subgroupMap_surjective H)
  have := Fintype.ofFinite (H.map (ph k))
  have hn : ∀ n : ℕ, 0 < n → n < 5 → (n : k) ≠ 0 := fun n a b e => by
    have := Nat.le_of_dvd a ((CharP.cast_eq_zero_iff k p n).1 e); omega
  have h2 : (2 : k) ≠ 0 := by exact_mod_cast hn 2 (by omega) (by omega)
  have h3 : (3 : k) ≠ 0 := by exact_mod_cast hn 3 (by omega) (by omega)
  have hT2 : Two (H.map (ph k)) (OnePoint k) := by
    rintro ⟨_, g, hg, rfl⟩ h1
    exact two_gl h2 g fun e => h1 (Subtype.ext (Equiv.ext e))
  have w := hS 0 (-1) 1 0 (zero_mem _) (neg_mem (one_mem _)) (one_mem _) (zero_mem _) (by simp)
  have x := hS 2 0 0 2⁻¹ (ofNat_mem _ 2) (zero_mem _) (zero_mem _) (inv_mem (ofNat_mem _ 2)) (by simp [h2])
  obtain ⟨u, hu, eu⟩ := hS 1 1 0 1 (one_mem _) (one_mem _) (zero_mem _) (one_mem _) (by simp)
  obtain ⟨v, hv, ev⟩ := id w
  have tu : IsTranslationBy (ph k u) 1 := ⟨(smul_infty_eq_self_iff (g := u)).2 (by simp [eu]), fun z => by
    change u • (z : OnePoint k) = _
    rw [smul_some_eq_ite]; simp [eu]⟩
  let T : AddSubgroup k :=
    { carrier := {t | ∃ σ : H.map (ph k), IsTranslationBy σ.1 t}
      zero_mem' := ⟨1, IsTranslationBy.one⟩
      add_mem' := fun ⟨σ, h⟩ ⟨τ, h'⟩ => ⟨τ * σ, h'.mul h⟩
      neg_mem' := fun {t} ⟨σ, h⟩ => ⟨σ⁻¹, by rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, h.1], fun z => by
        rw [Subgroup.coe_inv, Equiv.Perm.inv_eq_iff_eq, h.2]; simp⟩ }
  set O := OrbitFinset (H.map (ph k)) (∞ : OnePoint k)
  have hI : ∀ g ∈ H, ∀ z ∈ O, g • z ∈ O := fun g hg z hz => invariant_orbitFinset _ (⟨ph k g, g, hg, rfl⟩ : H.map (ph k)) z hz
  have o0 : ((0 : k) : OnePoint k) ∈ O := by simpa [smul_infty_eq_ite, ev] using hI v hv _ (self_mem_orbitFinset _)
  have b0 : 0 < cb (H.map (ph k)) (∞ : OnePoint k) := card_pos.2 ⟨⟨ph k u, u, hu, rfl⟩, by
    have n1 : ph k u ≠ 1 := fun e => by simpa [e] using tu.2 0
    simp only [mem_filter]
    exact ⟨mem_univ _, fun e => n1 (congrArg Subtype.val e), ((mem_translationSubgroup_iff u).1 ⟨1, tu⟩).resolve_left n1⟩⟩
  have b3 : 3 ≤ cb (H.map (ph k)) (∞ : OnePoint k) := by
    obtain ⟨j, hj⟩ := exists_cb_add_one_eq_pow_gl_two hp H ∞
    rcases j with _ | j
    · rw [pow_zero] at hj; omega
    · have : p ≤ p ^ (j + 1) := Nat.le_self_pow (by omega) p
      omega
  have hc := wild hT2 ∞ b3 (one_lt_card.2 ⟨_, o0, _, self_mem_orbitFinset _, coe_ne_infty _⟩)
  have e : (univ.filter fun g : H.map (ph k) => g.1 ∈ TranslationSubgroup k) = insert 1 (univ.filter fun g : H.map (ph k) =>
      g ≠ 1 ∧ g • (∞ : OnePoint k) = ∞ ∧ ∀ z : OnePoint k, g • z = z → z = ∞) := by
    ext ⟨_, g, hg, rfl⟩
    simp only [mem_filter, mem_univ, true_and, mem_insert, mem_translationSubgroup_iff, Subtype.ext_iff, ne_eq]
    exact ⟨fun h => (em _).imp_right fun n => ⟨n, h.resolve_left n⟩, Or.imp_right And.right⟩
  have hTO : ∀ t ∈ T, (t : OnePoint k) ∈ O := fun t ⟨σ, h⟩ => by
    have := invariant_orbitFinset _ σ _ o0
    rwa [show σ • ((0 : k) : OnePoint k) = _ from h.2 0, zero_add] at this
  have hOT : ∀ t : k, (t : OnePoint k) ∈ O → t ∈ T := fun t ht => by
    have e2 : (univ.filter fun g : H.map (ph k) => g.1 ∈ TranslationSubgroup k).image (· • ((0 : k) : OnePoint k)) = O.erase ∞ := by
      refine eq_of_subset_of_card_le (fun z hz => ?_) ?_
      · obtain ⟨σ, hσ, rfl⟩ := mem_image.1 hz
        obtain ⟨s, hs⟩ := (mem_filter.1 hσ).2
        exact mem_erase.2 ⟨show σ.1 _ ≠ _ by rw [hs.2]; exact coe_ne_infty _, invariant_orbitFinset _ σ _ o0⟩
      · rw [card_image_of_injOn, e, card_insert_of_notMem (by simp), card_erase_of_mem (self_mem_orbitFinset _), hc]
        · exact Nat.succ_le_succ (le_of_eq (by unfold cb; congr))
        intro σ hσ τ hτ est
        obtain ⟨s, hs⟩ := (mem_filter.1 hσ).2
        obtain ⟨r, hr⟩ := (mem_filter.1 hτ).2
        have : s = r := by simpa using (hs.2 0).symm.trans (est.trans (hr.2 0))
        refine Subtype.ext (Equiv.ext fun z => ?_)
        induction z using OnePoint.rec <;> simp [hs.1, hs.2, hr.1, hr.2, this]
    obtain ⟨σ, hσ, e3⟩ := mem_image.1 (e2 ▸ mem_erase.2 ⟨coe_ne_infty t, ht⟩)
    obtain ⟨s, hs⟩ := (mem_filter.1 hσ).2
    have : s = t := by simpa using (hs.2 0).symm.trans e3
    exact ⟨σ, this ▸ hs⟩
  have t1 : (1 : k) ∈ T := ⟨⟨_, u, hu, rfl⟩, tu⟩
  obtain ⟨F, hF⟩ := hua h2 T t1 fun t ht => by
    by_cases t0 : t = 0
    · simp [t0]
    refine hOT _ ?_
    simpa [smul_some_eq_ite, ev, t0] using hI v hv _ (hTO _ (neg_mem ht))
  refine ⟨F, Finite.of_injective (fun t : F => (⟨t.1, hTO _ ((hF _).1 t.2)⟩ : O)) fun a b e => ?_,
    fun a b c d => gen_sl w fun t ht => ?_, fun g hg => ?_⟩
  · simpa using e
  · obtain ⟨⟨_, g, hg, rfl⟩, h⟩ := (hF _).1 (div_mem ht (ofNat_mem F 3))
    have := unip h2 x hg h
    rwa [mul_div_cancel₀ _ h3] at this
  have hz : ∀ z ∈ O, ∀ t : k, g • z = t → t ∈ F := fun z hz t e => (hF t).2 (hOT t (e ▸ hI g hg z hz))
  obtain ⟨e, e0, h⟩ := cramer (F := F) (a := g 0 0) (b := g 0 1) (c := g 1 0) (d := g 1 1)
    (by rw [← Matrix.det_fin_two]; exact g.det_ne_zero)
    (pj_of_ratio_mem fun t e => hz _ (self_mem_orbitFinset _) t (by rw [smul_infty_eq_ite, e]))
    (pj_of_ratio_mem fun t e => hz _ o0 t (by simpa [smul_some_eq_ite] using e))
    (pj_of_ratio_mem fun t e => hz _ (hTO _ t1) t (by simpa [smul_some_eq_ite] using e))
  exact ⟨e, e0, by simpa [Fin.forall_fin_two, and_assoc] using h⟩
end TotallyRealModularity.D.h
namespace TotallyRealModularity.D
open CharactersWithLocalConditions AutomorphyLiftingStatement h
theorem largeImageCriterion_holds : LargeImageCriterion := by
  intro l _ H ρb Y h7 hh hf hS
  have : CharP (kl l) l := AutomorphicRepresentationsGL.LB.char_kl
  have : IsAlgClosed (kl l) := ValuationSubring.isAlgClosed_residueField _
  have r1 : ρb 1 = 1 := by simpa using hh 1 (one_mem H) 1 (one_mem H)
  let K : Subgroup (GL (Fin 2) (kl l)) :=
    { carrier := {s | ∃ g ∈ H, Y⁻¹ * ρb g * Y = s}
      one_mem' := ⟨1, one_mem H, by simp [r1]⟩
      mul_mem' := by
        rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
        exact ⟨a * b, mul_mem ha hb, by rw [hh a ha b hb]; group⟩
      inv_mem' := by
        rintro _ ⟨a, ha, rfl⟩
        refine ⟨a⁻¹, inv_mem ha, ?_⟩
        rw [show ρb a⁻¹ = (ρb a)⁻¹ from eq_inv_of_mul_eq_one_left (by rw [← hh _ (inv_mem ha) a ha, inv_mul_cancel, r1])]
        group }
  have : Finite K := (hf.image fun s => Y⁻¹ * s * Y).subset (by rintro _ ⟨g, hg, rfl⟩; exact ⟨_, ⟨g, hg, rfl⟩, rfl⟩)
  obtain ⟨F, hF, h1, h2⟩ := core (H := K) (p := l) Fact.out (by omega) fun a b c d ha hb hc hd e =>
    ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero !![a, b; c, d] (by simp [e]),
      hS _ (by simpa using e) (by simp [Fin.forall_fin_two, ha, hb, hc, hd]), rfl⟩
  refine ⟨F, Y, hF, fun s hs => ?_, fun g hg => ?_⟩
  · obtain ⟨_, ⟨g, hg, rfl⟩, e⟩ := h1 _ _ _ _ (s.val 0 0).2 (s.val 0 1).2 (s.val 1 0).2 (s.val 1 1).2
      (by rw [Matrix.det_fin_two] at hs; exact_mod_cast hs)
    refine ⟨g, hg, ?_⟩
    rw [G.em, show Matrix.GeneralLinearGroup.map F.subtype s = Y⁻¹ * ρb g * Y from
      Units.ext ((Matrix.eta_fin_two _).trans e.symm)]
    group
  · obtain ⟨e, e0, he⟩ := h2 _ ⟨g, hg, rfl⟩
    let M : Matrix (Fin 2) (Fin 2) F := Matrix.of fun i j => ⟨_, he i j⟩
    have eM : (Y⁻¹ * ρb g * Y).val = e • M.map F.subtype := by
      ext i j; exact (mul_div_cancel₀ _ e0).symm
    have d0 : M.det ≠ 0 := fun d0 => (Y⁻¹ * ρb g * Y).det_ne_zero (by
      rw [eM, Matrix.det_smul, ← RingHom.mapMatrix_apply, ← RingHom.map_det, d0, map_zero, mul_zero])
    refine ⟨e, Matrix.GeneralLinearGroup.mkOfDetNeZero M d0, ?_⟩
    change _ = e • (Y.val * M.map F.subtype * (Y⁻¹).val)
    rw [← smul_mul_assoc, ← mul_smul_comm, ← eM, ← Units.val_mul, ← Units.val_mul]
    congr 1; group
end TotallyRealModularity.D
end
end
