import Gln.ArtinConjecture.SolubleLayers.LinearMethod.PerfectoidPolydiscs.DeterminantResidueClass.Defs
noncomputable section
open Filter Topology Function
namespace ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
open C.Rec Loc
variable {p : ℕ} [Fact p.Prime] {J ι : Type} [Fintype J] [DecidableEq J] [Fintype ι] [DecidableEq ι]

def sz (a : J → ℤ) : ℕ := ∑ j, (a j).natAbs

variable (p J) in
def serMod : Submodule ℂ_[p] ((J → ℤ) → ℂ_[p]) where
  carrier := {c | ∃ K : ℝ, ∀ a, ‖c a‖ * 4 ^ sz a ≤ K}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨_, h⟩ ⟨_, k⟩ => ⟨_, fun a => le_trans (by rw [← add_mul]; gcongr; exact norm_add_le _ _) (add_le_add (h a) (k a))⟩
  smul_mem' := fun t c ⟨K, h⟩ => ⟨‖t‖ * K, fun a => by rw [Pi.smul_apply, norm_smul, mul_assoc]; gcongr; exact h a⟩

variable (p J) in
def TorusLaurentSeries : Type := serMod p J
instance : AddCommGroup (TorusLaurentSeries p J) := inferInstanceAs (AddCommGroup (serMod p J))
instance : Module ℂ_[p] (TorusLaurentSeries p J) := inferInstanceAs (Module ℂ_[p] (serMod p J))

def cf (a : J → ℤ) : TorusLaurentSeries p J →ₗ[ℂ_[p]] ℂ_[p] := LinearMap.proj a ∘ₗ (serMod p J).subtype
@[ext] theorem TorusLaurentSeries.ext {c d : TorusLaurentSeries p J} (h : ∀ a, cf a c = cf a d) : c = d := Subtype.ext (funext h)
theorem TorusLaurentSeries.bdd (c : TorusLaurentSeries p J) : ∃ K : ℝ, ∀ a, ‖cf a c‖ * 4 ^ sz a ≤ K := Subtype.prop (p := (· ∈ serMod p J)) c
def TorusLaurentSeries.mk (c : (J → ℤ) → ℂ_[p]) (h : ∃ K : ℝ, ∀ a, ‖c a‖ * 4 ^ sz a ≤ K) : TorusLaurentSeries p J := ⟨c, h⟩
@[simp] theorem laurentCoeff_mk (c : (J → ℤ) → ℂ_[p]) (h a) : cf a (.mk c h) = c a := rfl

def dirac (b : J → ℤ) : TorusLaurentSeries p J := .mk (fun a => if a = b then 1 else 0) ⟨4 ^ sz b, fun a => by split_ifs with h <;> simp [h]⟩

def oper (b : J → ℤ) (w : (J → ℤ) → ℤ) : Module.End ℂ_[p] (TorusLaurentSeries p J) where
  toFun c := .mk (fun a => w a * cf (a + b) c) <| let ⟨K, h⟩ := c.bdd; ⟨K * 4 ^ sz b, fun a => calc
    _ ≤ 1 * ‖cf (a + b) c‖ * 4 ^ (sz (a + b) + sz b) := by
      rw [norm_mul]; gcongr
      · exact IsUltrametricDist.norm_intCast_le_one _ _
      · norm_num
      · rw [sz, sz, sz, ← Finset.sum_add_distrib]; exact Finset.sum_le_sum fun j _ => by rw [Pi.add_apply]; omega
    _ ≤ _ := by rw [one_mul, pow_add, ← mul_assoc]; gcongr; exact h _⟩
  map_add' _ _ := by ext; simp [mul_add]
  map_smul' _ _ := by ext; simp [mul_left_comm]

def shift (b : J → ℤ) : Module.End ℂ_[p] (TorusLaurentSeries p J) := oper (-b) 1
def der (j : J) : Module.End ℂ_[p] (TorusLaurentSeries p J) := oper (Pi.single j 1) fun a => a j + 1
def pr (j : J) : Module.End ℂ_[p] (TorusLaurentSeries p J) := oper 0 fun a => if 0 ≤ a j then 1 else 0

section
variable (a b : J → ℤ) (c : TorusLaurentSeries p J) (i j : J)
@[simp] theorem laurentCoeff_shift : cf a (shift b c) = cf (a - b) c := by simp [shift, oper, sub_eq_add_neg]
@[simp] theorem laurentCoeff_deriv : cf a (der j c) = (a j + 1) * cf (a + Pi.single j 1) c := by simp [der, oper]
@[simp] theorem laurentCoeff_nonnegPart : cf a (pr j c) = if 0 ≤ a j then cf a c else 0 := by simp [pr, oper]
@[simp] theorem nonnegPart_idem : pr j (pr j c) = pr j c := by ext; simp only [laurentCoeff_nonnegPart]; split_ifs <;> rfl
theorem nonnegPart_comm : pr i (pr j c) = pr j (pr i c) := by ext; simp only [laurentCoeff_nonnegPart]; split_ifs <;> rfl
theorem der_comm : der i (der j c) = der j (der i c) := by
  rcases eq_or_ne i j with rfl | h
  · rfl
  ext a; simp [h, h.symm, add_right_comm a, mul_left_comm]
theorem der_shift : der i (shift (Pi.single j 1) c) = shift (Pi.single j 1) (der i c) + if i = j then c else 0 := by
  ext a; split_ifs with h <;> simp [h, add_mul, add_sub_right_comm a]
end

variable (p) in
def sup (j : J) (A : Set ℤ) : Submodule ℂ_[p] (TorusLaurentSeries p J) where
  carrier := {c | ∀ a : J → ℤ, a j ∉ A → cf a c = 0}
  zero_mem' := by simp
  add_mem' h k a e := by simp [h a e, k a e]
  smul_mem' _ _ h a e := by simp [h a e]

section
variable {c : TorusLaurentSeries p J} {j : J} {A B : Set ℤ}
theorem proj_mem₂ (j : J) (c : TorusLaurentSeries p J) : pr j c ∈ sup p j (.Ici 0) := fun a h => by rw [laurentCoeff_nonnegPart]; exact if_neg h
theorem proj_eq_self_of_mem_support (h : c ∈ sup p j (.Ici 0)) : pr j c = c := by ext a; rw [laurentCoeff_nonnegPart]; split_ifs with e; exacts [rfl, (h a e).symm]
theorem sup_mono (h : c ∈ sup p j A) (l : A ⊆ B) : c ∈ sup p j B := fun a e => h a fun k => e (l k)
theorem nonnegPart_mem_supported (h : c ∈ sup p j A) (i) : pr i c ∈ sup p j A := fun a e => by simp [h a e]
theorem sup_shift (h : c ∈ sup p j A) {b : J → ℤ} (l : ∀ n ∈ A, n + b j ∈ B) : shift b c ∈ sup p j B := fun a e => by
  rw [laurentCoeff_shift]; exact h _ fun k => e (by simpa using l _ k)
theorem sup_up (h : c ∈ sup p j (.Ici 0)) (i) : shift (Pi.single i 1) c ∈ sup p j (.Ici 0) :=
  sup_shift h (by simp only [Set.mem_Ici, Pi.single_apply]; split_ifs <;> omega)
theorem sup_der (h : c ∈ sup p j (.Ici 0)) (i) : der i c ∈ sup p j (.Ici 0) := fun a e => by
  by_cases k : a i = -1
  · simp [k]
  rw [laurentCoeff_deriv, h, mul_zero]
  by_cases l : j = i <;> simp_all; omega
end

def act : MvPolynomial ι ℂ_[p] →ₐ[ℂ_[p]] Module.End ℂ_[p] (TorusLaurentSeries p (Option ι)) := AddMonoidAlgebra.lift _ _ _
  { toFun e := shift (Finsupp.linearCombination ℕ (fun i : ι => (Pi.single (some i) 1 : Option ι → ℤ)) e.toAdd)
    map_one' := by ext; simp
    map_mul' _ _ := by ext; simp [sub_sub] }

@[simp] theorem act_X (i : ι) : act (p := p) (.X i) = shift (Pi.single (some i) 1) := (AddMonoidAlgebra.lift_single ..).trans (by simp)

@[elab_as_elim] theorem poly_ind {Q : MvPolynomial ι ℂ_[p] → Prop} (P) (C : ∀ t, Q (.C t)) (add : ∀ P P', Q P → Q P' → Q (P + P'))
    (X : ∀ P i, Q P → Q (.X i * P)) : Q P := P.induction_on C add fun P i h => mul_comm (.X i) P ▸ X P i h

variable (Δ P f : MvPolynomial ι ℂ_[p]) (c : TorusLaurentSeries p (Option ι))

theorem act_mem {S : Submodule ℂ_[p] (TorusLaurentSeries p (Option ι))} {c} (h : c ∈ S) (k : ∀ c ∈ S, ∀ i, shift (Pi.single (some i) 1) c ∈ S) : act P c ∈ S := by
  induction P using poly_ind with
  | C t => simpa using S.smul_mem t h
  | add _ _ a b => simpa using add_mem a b
  | X P i a => simpa using k _ a i

theorem sup_act {c : TorusLaurentSeries p (Option ι)} {j} (h : c ∈ sup p j (.Ici 0)) : act P c ∈ sup p j (.Ici 0) := act_mem P h fun _ h _ => sup_up h _
theorem sup_act' {c : TorusLaurentSeries p (Option ι)} {A} (h : c ∈ sup p none A) : act P c ∈ sup p none A := act_mem P h fun _ h _ => sup_shift h (by simp)

theorem der_act (i : ι) : der (some i) (act P c) = act P (der (some i) c) + act (MvPolynomial.pderiv i P) c := by
  induction P using poly_ind with
  | C t => simp
  | add _ _ a b => simp [a, b]; abel
  | X P j a => by_cases e : j = i <;> simp [der_shift, a, e, eq_comm (a := i), add_assoc]

theorem der_act' : der none (act P c) = act P (der none c) := by induction P using poly_ind <;> simp [der_shift, *]

theorem shift_act (b) : shift b (act P c) = act P (shift b c) := by
  induction P using poly_ind with
  | C t => simp
  | add _ _ a b => simp [a, b]
  | X P j a => ext; simp [← a, sub_right_comm]

def nab : Option ι → Module.End ℂ_[p] (TorusLaurentSeries p (Option ι))
  | none => act Δ - shift (Pi.single none 1)
  | some i => der (some i) + act (MvPolynomial.pderiv i Δ) * der none

theorem nabla_comm (i j) : nab Δ i (nab Δ j c) = nab Δ j (nab Δ i c) := by
  have ac (P Q : MvPolynomial ι ℂ_[p]) (c) : act P (act Q c) = act Q (act P c) := LinearMap.congr_fun ((Commute.all P Q).map act).eq c
  have this (i) : nab Δ none (nab Δ (some i) c) = nab Δ (some i) (nab Δ none c) := by
    simp [nab, der_act, der_act', der_shift, shift_act, ac Δ]; abel
  rcases i with _ | i <;> rcases j with _ | j
  · rfl
  · exact this j
  · exact (this i).symm
  have e (P : MvPolynomial ι ℂ_[p]) : MvPolynomial.pderiv i (MvPolynomial.pderiv j P) = MvPolynomial.pderiv j (MvPolynomial.pderiv i P) := by
    refine sub_eq_zero.1 (DFunLike.congr_fun (MvPolynomial.derivation_ext (D₁ := ⁅MvPolynomial.pderiv (R := ℂ_[p]) i, MvPolynomial.pderiv (R := ℂ_[p]) j⁆) (D₂ := 0) fun k => ?_) P)
    simp only [Derivation.commutator_apply, MvPolynomial.pderiv_X, Pi.single_apply]; split_ifs <;> simp
  simp only [nab, LinearMap.add_apply, Module.End.mul_apply, map_add, der_act, der_act', e, der_comm c none (some _), der_comm c (some i) (some j),
    ac (MvPolynomial.pderiv i Δ) (MvPolynomial.pderiv j Δ)]
  abel

theorem nabla_mem_supported_Ici {c : TorusLaurentSeries p (Option ι)} {j} (h : c ∈ sup p j (.Ici 0)) : ∀ i, nab Δ i c ∈ sup p j (.Ici 0)
  | none => sub_mem (sup_act _ h) (sup_up h _)
  | some _ => add_mem (sup_der h _) (sup_act _ (sup_der h _))

def ix (m : ℤ) (e : ι →₀ ℕ) (j : Option ι) : ℤ := j.elim m fun i => -1 - e i

@[simp] theorem exponentIndex_none (m) (e : ι →₀ ℕ) : ix m e none = m := rfl
@[simp] theorem exponentIndex_some (m) (e : ι →₀ ℕ) (i) : ix m e (some i) = -1 - e i := rfl
@[simp] theorem exponentIndex_inj {m m'} {e e' : ι →₀ ℕ} : ix m e = ix m' e' ↔ m = m' ∧ e = e' := by simp [funext_iff, Option.forall, Finsupp.ext_iff]

def rd (m : ℤ) : MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] TorusLaurentSeries p (Option ι) →ₗ[ℂ_[p]] ℂ_[p] := (MvPolynomial.basisMonomials ι ℂ_[p]).constr ℂ_[p] fun e => cf (ix m e)

@[simp] theorem rd_monomial_eq_mul_cf (m e t) : rd m (MvPolynomial.monomial e t) c = t * cf (ix m e) c := by
  rw [show MvPolynomial.monomial e t = t • MvPolynomial.basisMonomials ι ℂ_[p] e by simp [MvPolynomial.smul_monomial], map_smul, rd,
    Module.Basis.constr_basis]; rfl

theorem residue_eq_linearMap_apply {m} {c : TorusLaurentSeries p (Option ι)} (L : MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]) (h : ∀ e, cf (ix m e) c = L (MvPolynomial.monomial e 1)) :
    rd m f c = L f := LinearMap.congr_fun ((MvPolynomial.basisMonomials ι ℂ_[p]).ext (f₁ := (rd m).flip c) (by simpa)) f

theorem residue_act₂ (m) : rd m f (act P c) = rd m (P * f) c := by
  induction P using poly_ind generalizing f with
  | C t => simp [MvPolynomial.C_mul']
  | add _ _ a b => simp [a, b, add_mul]
  | X P j a =>
    rw [mul_rotate, mul_assoc, ← a, map_mul, act_X]
    refine residue_eq_linearMap_apply f ((rd m).flip (act P c) ∘ₗ LinearMap.mulRight _ (.X j)) fun e => ?_
    have : ix m e - Pi.single (some j) 1 = ix m (e + .single j 1) := by
      ext (_ | i); simp; by_cases h : i = j <;> simp [h, sub_sub]
    simp [MvPolynomial.X, this]

theorem rd_der_some (m i) : rd m f (der (some i) c) = -rd m (MvPolynomial.pderiv i f) c := by
  refine residue_eq_linearMap_apply f (-((rd m).flip c ∘ₗ (MvPolynomial.pderiv i).toLinearMap)) fun e => ?_
  by_cases h : e i = 0
  · simp [h]
  have : ix m e + Pi.single (some i) 1 = ix m (e - .single i 1) := by
    ext (_ | j); simp; by_cases h : j = i <;> simp [h]; omega
  simp [this]; ring

theorem rd_der_none (m : ℤ) : rd m f (der none c) = (m + 1) * rd (m + 1) f c := residue_eq_linearMap_apply f ((m + 1 : ℂ_[p]) • (rd (m + 1)).flip c) fun e => by
  simp [show ix m e + Pi.single none 1 = ix (m + 1) e by ext (_ | j) <;> simp]

theorem rd_shift_single (m k : ℤ) : rd m f (shift (Pi.single none k) c) = rd (m - k) f c := residue_eq_linearMap_apply f ((rd (m - k)).flip c) fun e => by
  simp [show ix m e - Pi.single none k = ix (m - k) e by ext (_ | j) <;> simp]

theorem residue_nonnegPart (m : ℤ) : rd m f (pr none c) = if 0 ≤ m then rd m f c else 0 := by
  split_ifs with h
  exacts [residue_eq_linearMap_apply f ((rd m).flip c) (by simp [h]), residue_eq_linearMap_apply f 0 (by simp [h])]

theorem eq_zero_of_residue_eq_zero {B : Type} [AddCommGroup B] [Module ℂ_[p] B] (L : TorusLaurentSeries p (Option ι) →ₗ[ℂ_[p]] B) (hL : ∀ i c, L (pr (some i) c) = 0)
    {c} (h : ∀ m f, rd m f c = 0) : L c = 0 := by
  have key (S : Finset ι) : ∃ d, L d = L c ∧ ∀ a, cf a d = if ∀ i ∈ S, a (some i) < 0 then cf a c else 0 := by
    induction S using Finset.induction with
    | empty => exact ⟨c, by simp⟩
    | insert i S _ ih =>
      obtain ⟨d, h, k⟩ := ih
      refine ⟨d - pr (some i) d, by simp [hL, h], fun a => ?_⟩
      rcases lt_or_ge (a (some i)) 0 with l | l
      · simp [k, l, l.not_ge]
      · simp [l, l.not_gt]
  obtain ⟨d, e, k⟩ := key .univ
  rw [← e, show d = 0 from TorusLaurentSeries.ext fun a => ?_, map_zero]
  rw [k]; split_ifs with l
  swap; rfl
  obtain ⟨m, e, rfl⟩ : ∃ m e, a = ix m e := ⟨a none, Finsupp.equivFunOnFinite.symm fun i => (-1 - a (some i)).toNat, by
    ext (_ | i); rfl; have := l i (by simp); simp; omega⟩
  simpa using h m (MvPolynomial.monomial e 1)

variable {Δ} {res : ℕ → MvPolynomial ι ℂ_[p] →ₗ[ℂ_[p]] ℂ_[p]}

theorem IsResidue.exists_series (h : IsResidue Δ res) : ∃ t : ℂ_[p], t ≠ 0 ∧ ∃ R ∈ sup p none (.Ici 0),
    (∀ (m : ℕ) f, rd (m - 1) f R = t ^ m * res m f) ∧ ∀ j m f, rd m f (nab (t⁻¹ • Δ) j R) = 0 := by
  obtain ⟨⟨C, hC⟩, d, hd⟩ := And.intro h.bound h.vanish
  have C0 : 0 ≤ C := by simpa using (norm_nonneg _).trans (hC 1 0)
  obtain ⟨ε, e0, e1⟩ := exists_pos_mul_lt one_pos (C * 4 ^ (d + 1))
  obtain ⟨t, t0, t1⟩ := NormedField.exists_norm_lt ℂ_[p] e0
  rw [norm_pos_iff] at t0
  let L (m : ℤ) := t ^ (m + 1).toNat • res (m + 1).toNat
  have L0 {m} (l : m < 0) : L m = 0 := by simp [L, show (m + 1).toNat = 0 by omega, h.zero]
  obtain ⟨c, h1, h2⟩ : ∃ c : (Option ι → ℤ) → ℂ_[p], (∀ m e, c (ix m e) = L m (MvPolynomial.monomial e 1)) ∧ ∀ a, c a ≠ 0 → ∃ m e, ix m e = a :=
    ⟨extend (uncurry ix) (fun x => L x.1 (MvPolynomial.monomial x.2 1)) 0,
      fun m e => Injective.extend_apply (f := uncurry ix) (fun _ _ h => Prod.ext_iff.2 (exponentIndex_inj.1 h)) _ _ (m, e),
      fun a => not_imp_comm.1 fun h => extend_apply' _ _ _ (by simpa using h)⟩
  have hb : ∃ K : ℝ, ∀ a, ‖c a‖ * 4 ^ sz a ≤ K := ⟨4 ^ Fintype.card ι, fun a => by
    by_cases z : c a = 0
    · simp [z]
    obtain ⟨m, e, rfl⟩ := h2 a z
    rw [h1] at z ⊢
    lift m to ℕ using not_lt.1 fun l => z (by simp [L0 l])
    have l : e.degree ≤ d * (m + 1) := not_lt.1 fun l => z (by simp [L, hd _ _ l])
    have : sz (ix m e) = m + (e.degree + Fintype.card ι) := by
      simp [sz, show ∀ i, (-1 - e i : ℤ).natAbs = e i + 1 by omega, Finset.sum_add_distrib, Finsupp.degree_eq_sum]
    calc _ ≤ ε ^ (m + 1) * C ^ (m + 1) * 4 ^ (m + 1 + (d * (m + 1) + Fintype.card ι)) := by
          simp only [L, Int.toNat_natCast_add_one, LinearMap.smul_apply, norm_smul, norm_pow]
          exact mul_le_mul (by gcongr; exact hC _ _) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
      _ = (C * 4 ^ (d + 1) * ε) ^ (m + 1) * 4 ^ Fintype.card ι := by ring
      _ ≤ _ := mul_le_of_le_one_left (by positivity) (pow_le_one₀ (by positivity) e1.le)⟩
  have eR (m f) : rd m f (.mk c hb) = L m f := residue_eq_linearMap_apply f _ (h1 m)
  refine ⟨t, t0, .mk c hb, fun a l => ?_, fun m f => by simp [eR, L], fun j m f => ?_⟩
  · by_contra z
    obtain ⟨m, e, rfl⟩ := h2 a z
    simp [h1, L0 (m := m) (not_le.1 l)] at z
  rcases j with _ | i <;>
    simp only [nab, LinearMap.sub_apply, LinearMap.add_apply, Module.End.mul_apply, map_add, map_sub, residue_act₂, rd_shift_single, rd_der_some, rd_der_none, eR]
  · rcases lt_or_ge m 0 with l | l
    · simp [L0 l, L0 (m := m - 1) (by omega)]
    lift m to ℕ using l
    simp [L, h.mul]; field_simp; ring
  · rcases lt_or_ge (m + 1) 0 with l | l
    · simp [L0 l, L0 (m := m) (by omega)]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, m = n - 1 := ⟨(m + 1).toNat, by omega⟩
    simp [L, h.der]; field_simp; ring

end ArtinSoluble.L.BerkovichSpaces.DeterminantResidueClass
