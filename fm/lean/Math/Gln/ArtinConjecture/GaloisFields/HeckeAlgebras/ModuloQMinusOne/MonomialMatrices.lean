import Gln.ArtinConjecture.GaloisFields.Statements.LocalLemmas.JacquetModules
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.DoubleCosetCount
import Gln.Functoriality.SmallRank.AutomorphicForms.CuspFormVectors.LocalHeckeOperators
import Gln.Functoriality.SmallRank.Adeles.AdelicGroups.Topology
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.f44
open ArtinGalois.CyclicBaseChangeInputs ArtinGalois.ParahoricJacquetModule
variable {x : LocalCorrespondence.LF} {n : ℕ}
abbrev O (x : LocalCorrespondence.LF) := x.v.adicCompletionIntegers x.F
abbrev G (x : LocalCorrespondence.LF) (n : ℕ) := GL (Fin n) x.K

theorem mem_integralGL_iff_entries {g : G x n} :
    g ∈ RamanujanSelberg.KO x.v n ↔ (∀ p q, Valued.v (g.val p q) ≤ 1) ∧ ∀ p q, Valued.v ((g⁻¹).val p q) ≤ 1 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨fun p q => (u.val p q).2, fun p q => ?_⟩
    rw [← map_inv]
    exact ((u⁻¹).val p q).2
  · rintro ⟨h, h'⟩
    refine ⟨⟨Matrix.of fun p q => (⟨g.val p q, h p q⟩ : O x),
      Matrix.of fun p q => (⟨(g⁻¹).val p q, h' p q⟩ : O x), ?_, ?_⟩, ?_⟩
    · apply Matrix.map_injective (f := (O x).subtype) Subtype.val_injective
      simp only [Matrix.map_mul]
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.mul_inv
    · apply Matrix.map_injective (f := (O x).subtype) Subtype.val_injective
      simp only [Matrix.map_mul]
      rw [Matrix.map_one _ (map_zero _) (map_one _)]
      exact g.inv_mul
    · exact Units.ext rfl

def IsBlockTriangularModMaximalIdeal (i : ℕ) (M : Matrix (Fin n) (Fin n) x.K) : Prop :=
  (∀ p q, Valued.v (M p q) ≤ 1) ∧ ∀ p q : Fin n, i ≤ p.val → q.val < i → Valued.v (M p q) < 1

theorem lt_le {a b : WithZero (Multiplicative ℤ)} (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_of_le_one_right' hb).trans_lt ha

theorem le_lt {a b : WithZero (Multiplicative ℤ)} (ha : a ≤ 1) (hb : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_left' ha).trans_lt hb

theorem IsBlockTriangularModMaximalIdeal.one (i : ℕ) : IsBlockTriangularModMaximalIdeal (x := x) (n := n) i 1 := by
  refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
  · rw [one_apply]; split_ifs <;> simp
  · rw [one_apply_ne (by rintro rfl; omega)]; simp

theorem IsBlockTriangularModMaximalIdeal.add {i : ℕ} {M N : Matrix (Fin n) (Fin n) x.K} (h : IsBlockTriangularModMaximalIdeal i M) (h' : IsBlockTriangularModMaximalIdeal i N) : IsBlockTriangularModMaximalIdeal i (M + N) :=
  ⟨fun p q => Valuation.map_add_le _ (h.1 p q) (h'.1 p q),
    fun p q hp hq => Valuation.map_add_lt _ (h.2 p q hp hq) (h'.2 p q hp hq)⟩

theorem IsBlockTriangularModMaximalIdeal.smul {i : ℕ} {M : Matrix (Fin n) (Fin n) x.K} (h : IsBlockTriangularModMaximalIdeal i M) {c : x.K} (hc : Valued.v c ≤ 1) :
    IsBlockTriangularModMaximalIdeal i (c • M) :=
  ⟨fun p q => by rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact mul_le_one' hc (h.1 p q),
    fun p q hp hq => by
      rw [Matrix.smul_apply, smul_eq_mul, map_mul]; exact le_lt hc (h.2 p q hp hq)⟩

theorem IsBlockTriangularModMaximalIdeal.mul {i : ℕ} {M N : Matrix (Fin n) (Fin n) x.K} (h : IsBlockTriangularModMaximalIdeal i M) (h' : IsBlockTriangularModMaximalIdeal i N) : IsBlockTriangularModMaximalIdeal i (M * N) := by
  refine ⟨fun p q => ?_, fun p q hp hq => ?_⟩
  · rw [mul_apply]
    exact Valuation.map_sum_le _ fun r _ => by rw [map_mul]; exact mul_le_one' (h.1 p r) (h'.1 r q)
  · rw [mul_apply]
    refine Valuation.map_sum_lt _ one_ne_zero fun r _ => ?_
    rw [map_mul]
    rcases lt_or_ge r.val i with hr | hr
    · exact lt_le (h.2 p r hp hr) (h'.1 r q)
    · exact le_lt (h.1 p r) (h'.2 r q hr hq)

theorem j1_inv {i : ℕ} {g : G x n} (hg : g ∈ J1 (x := x) i) : g⁻¹ ∈ J1 (x := x) i := by
  obtain ⟨hk, hlow⟩ := hg
  refine ⟨(RamanujanSelberg.KO x.v n).inv_mem hk, ?_⟩
  obtain ⟨u, rfl⟩ := hk
  let U := Matrix.GeneralLinearGroup.map (n := Fin n) (IsLocalRing.residue (O x)) u
  let b : Fin n → ℕ := fun a => if a.val < i then 0 else 1
  have hU : U.val.BlockTriangular b := fun p q hpq => by
    have hp : i ≤ p.val ∧ q.val < i := by simp only [b] at hpq; split_ifs at hpq <;> omega
    exact (AutomorphyLiftingStatement.nonunit_iff x.v _).2 (hlow p q hp.1 hp.2)
  haveI := U.invertible
  have hU' : (U⁻¹).val.BlockTriangular b := by
    rw [Matrix.coe_units_inv]
    exact Matrix.blockTriangular_inv_of_blockTriangular hU
  intro p q hp hq
  have := hU' (i := p) (j := q) (by simp only [b]; split_ifs <;> omega)
  rw [← map_inv] at this ⊢
  exact (AutomorphyLiftingStatement.nonunit_iff x.v _).1 this

theorem j1_mul {i : ℕ} {g h : G x n} (hg : g ∈ J1 (x := x) i) (hh : h ∈ J1 (x := x) i) :
    g * h ∈ J1 (x := x) i :=
  ⟨(RamanujanSelberg.KO x.v n).mul_mem hg.1 hh.1,
    (IsBlockTriangularModMaximalIdeal.mul ⟨(mem_integralGL_iff_entries.1 hg.1).1, hg.2⟩ ⟨(mem_integralGL_iff_entries.1 hh.1).1, hh.2⟩).2⟩

theorem j1_one (i : ℕ) : (1 : G x n) ∈ J1 (x := x) i := ⟨(RamanujanSelberg.KO x.v n).one_mem, (IsBlockTriangularModMaximalIdeal.one i).2⟩

theorem coe_parahoricSubgroup (i : ℕ) : (J1g (x := x) (n := n) i : Set (G x n)) = J1 i := by
  let S : Subgroup (G x n) :=
    { carrier := J1 i, mul_mem' := j1_mul, one_mem' := j1_one i, inv_mem' := j1_inv }
  have : J1g (x := x) (n := n) i = S := Subgroup.closure_eq S
  rw [this]; rfl

theorem mem_parahoricSubgroup {i : ℕ} {g : G x n} :
    g ∈ J1g (x := x) (n := n) i ↔ g ∈ RamanujanSelberg.KO x.v n ∧ IsBlockTriangularModMaximalIdeal i g.val := by
  rw [← SetLike.mem_coe, coe_parahoricSubgroup]
  exact ⟨fun h => ⟨h.1, (mem_integralGL_iff_entries.1 h.1).1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem parahoricSubgroup_zero : J1g (x := x) (n := n) 0 = RamanujanSelberg.KO x.v n := by
  ext g
  exact ⟨fun h => (mem_parahoricSubgroup.1 h).1, fun h => mem_parahoricSubgroup.2 ⟨h, (mem_integralGL_iff_entries.1 h).1, fun p q _ hq => absurd hq (by omega)⟩⟩

theorem Mono.one (ϖ : x.Kˣ) : Mono ϖ (1 : G x n) :=
  ⟨1, 0, fun a b => by simp [one_apply, eq_comm]⟩

theorem Mono.mul {ϖ : x.Kˣ} {g h : G x n} : Mono ϖ g → Mono ϖ h → Mono ϖ (g * h) := by
  rintro ⟨s, e, hg⟩ ⟨s', e', hh⟩
  refine ⟨s * s', fun c => e (s' c) + e' c, fun a c => ?_⟩
  rw [Units.val_mul, mul_apply, Finset.sum_eq_single (s' c)]
  · rw [hg, hh, if_pos rfl, Equiv.Perm.mul_apply]
    split_ifs with h1
    · rw [_root_.zpow_add, Units.val_mul]
    · simp
  · intro b _ hb; rw [hh, if_neg (Ne.symm hb), mul_zero]
  · simp

theorem mono_inv_val {ϖ : x.Kˣ} {g : G x n} {s : Equiv.Perm (Fin n)} {e : Fin n → ℤ}
    (hg : ∀ a b, g.val a b = if s b = a then ((ϖ ^ e b : x.Kˣ) : x.K) else 0) (a b : Fin n) :
    (g⁻¹).val a b = if s a = b then ((ϖ ^ (-e a) : x.Kˣ) : x.K) else 0 := by
  let N : Matrix (Fin n) (Fin n) x.K := Matrix.of fun a b => if s a = b then ((ϖ ^ (-e a) : x.Kˣ) : x.K) else 0
  have h : g.val * N = 1 := by
    ext p q
    rw [mul_apply, Finset.sum_eq_single (s.symm q)]
    · simp only [N, of_apply, hg, Equiv.apply_symm_apply, if_true, one_apply]
      split_ifs with h1 h2 h2
      · rw [← Units.val_mul, ← _root_.zpow_add, add_neg_cancel, zpow_zero, Units.val_one]
      · exact absurd h1.symm h2
      · exact absurd h2.symm h1
      · simp
    · intro c _ hc
      simp only [N, of_apply]
      rw [if_neg (fun h1 => hc (by rw [← h1, Equiv.symm_apply_apply])), mul_zero]
    · simp
  rw [Units.inv_eq_of_mul_eq_one_right h]; rfl

theorem Mono.inv {ϖ : x.Kˣ} {g : G x n} : Mono ϖ g → Mono ϖ g⁻¹ := by
  rintro ⟨s, e, hg⟩
  refine ⟨s.symm, fun b => -e (s.symm b), fun a b => ?_⟩
  rw [mono_inv_val hg]
  by_cases h : s a = b
  · subst h; simp
  · rw [if_neg h, if_neg]; rintro rfl; simp at h

theorem mem_monomialGroup {ϖ : x.Kˣ} {g : G x n} : g ∈ MonomialSubgroup (x := x) (n := n) ϖ ↔ Mono ϖ g := by
  let S : Subgroup (G x n) :=
    { carrier := {g | Mono ϖ g}, mul_mem' := Mono.mul, one_mem' := Mono.one ϖ, inv_mem' := Mono.inv }
  have : MonomialSubgroup (x := x) (n := n) ϖ = S := Subgroup.closure_eq S
  rw [this]; rfl

def D : (Fin n → (O x)ˣ) →* G x n :=
  MonoidHom.mk' (fun t => diagonalGL₂ fun a => Units.map ((O x).subtype : O x →* x.K) (t a)) fun t t' => by
    refine Units.ext ?_
    show (diagonal fun a => _) = diagonal _ * diagonal _
    rw [diagonal_mul_diagonal]
    rfl

theorem D_val (t : Fin n → (O x)ˣ) : (D t).val = diagonal fun a => ((t a : O x) : x.K) := rfl

theorem D_mem (t : Fin n → (O x)ˣ) (i : ℕ) : D t ∈ J1g (x := x) (n := n) i := by
  have h : ∀ (u : Fin n → (O x)ˣ) p q, Valued.v ((D u).val p q) ≤ 1 := fun u p q => by
    rw [D_val, diagonal_apply]; split_ifs with h
    · exact (u p : O x).2
    · simp
  refine mem_parahoricSubgroup.2 ⟨mem_integralGL_iff_entries.2 ⟨h t, ?_⟩, h t, fun p q hp hq => ?_⟩
  · rw [← map_inv]; exact h t⁻¹
  · rw [D_val, diagonal_apply_ne _ (by rintro rfl; omega)]; simp

theorem D_conj {ϖ : x.Kˣ} {y : G x n} (hy : Mono ϖ y) (t : Fin n → (O x)ˣ) :
    ∃ t' : Fin n → (O x)ˣ, D t * y = y * D t' := by
  obtain ⟨s, e, hy⟩ := hy
  refine ⟨fun a => t (s a), Units.ext ?_⟩
  ext a b
  rw [Units.val_mul, Units.val_mul, D_val, D_val, diagonal_mul, mul_diagonal, hy]
  split_ifs with h
  · subst h; rw [mul_comm]
  · simp

end ArtinGaloisProofs.f44
