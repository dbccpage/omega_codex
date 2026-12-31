import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionFormalism
import Gln.Functoriality.SmallRank.GaloisRepresentations.WeilDeligne.Statement
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.DescentFromCyclicSubgroups
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.SupercuspidalComponents
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.ProductFunctionOperator
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.SymmetricPowerInduction
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.TraceFunctionsOnWeilElements
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.CentraliserElement
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.GeometricSideVanishing
import Gln.Functoriality.SmallRank.AutomorphicForms.NonSolubleDescent.NonvanishingTestFunction
import Gln.Functoriality.SmallRank.AutomorphicForms.SolubleTransfers.GroupRingCancellation
import Gln.Functoriality.SmallRank.GaloisRepresentations.SolubleArtin.PrescribedCharacters
import Gln.Functoriality.SmallRank.PadicGroups.LocalLanglands.MainTheorems
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option linter.style.haveILetI false
noncomputable section
namespace NonSolubleDescent
namespace SylowEquivariantSections
open Subgroup
variable {Γ : Type} [Group Γ] [Fintype Γ] {A : Type} [CommRing A] [Algebra ℂ A]
def ef (H : Subgroup Γ) (f : Γ → ℂˣ) (x : Γ) : ℂ := if x ∈ H then f x else 0
def IsMultiplicativeOn (H : Subgroup Γ) (f : Γ → ℂˣ) : Prop := ∀ x ∈ H, ∀ y ∈ H, f (x * y) = f x * f y
def IsMultiplicativeOn.hom {H : Subgroup Γ} {f : Γ → ℂˣ} (h : IsMultiplicativeOn H f) : H →* ℂˣ :=
  MonoidHom.mk' (fun x => f x) fun x y => h x x.2 y y.2
lemma IsMultiplicativeOn.ec {H : Subgroup Γ} {f : Γ → ℂˣ} (h : IsMultiplicativeOn H f) : ec H h.hom = ef H f := by
  funext x; by_cases hx : x ∈ H <;> simp [NonSolubleDescent.ec, e0, ef, hx, IsMultiplicativeOn.hom]
lemma IsMultiplicativeOn.pow {H : Subgroup Γ} {f : Γ → ℂˣ} (h : IsMultiplicativeOn H f) {x : Γ} (hx : x ∈ H) (j : ℕ) : f (x ^ j) = f x ^ j :=
  map_pow h.hom ⟨x, hx⟩ j
lemma IsMultiplicativeOn.one {H : Subgroup Γ} {f : Γ → ℂˣ} (h : IsMultiplicativeOn H f) : f 1 = 1 := map_one h.hom
lemma IsMultiplicativeOn.mono {H H' : Subgroup Γ} {f : Γ → ℂˣ} (h : IsMultiplicativeOn H f) (l : H' ≤ H) : IsMultiplicativeOn H' f :=
  fun x hx y hy => h x (l hx) y (l hy)
lemma mem_conjSubgroup_iff₇ {g x : Γ} {H : Subgroup Γ} : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩
lemma indicator_mul_extendByZero {H H' : Subgroup Γ} (l : H' ≤ H) (f : Γ → ℂˣ) : subgroupIndicator₂ H' * ef H f = ef H' f := by
  funext x; by_cases hx : x ∈ H'
  · simp [subgroupIndicator₂, ef, hx, l hx]
  · simp [subgroupIndicator₂, ef, hx]
lemma ind_ind {H H' : Subgroup Γ} (l : H' ≤ H) : subgroupIndicator₂ H' * subgroupIndicator₂ H = subgroupIndicator₂ H' := by
  funext x; by_cases hx : x ∈ H'
  · simp [subgroupIndicator₂, hx, l hx]
  · simp [subgroupIndicator₂, hx]
lemma ef_mul_ef (H : Subgroup Γ) (f f' : Γ → ℂˣ) : ef H f * ef H f' = ef H (f * f') := by
  funext x; by_cases hx : x ∈ H <;> simp [ef, hx]
lemma ef_mul_ind1 (H : Subgroup Γ) (f : Γ → ℂˣ) : ef H f * subgroupIndicator₂ H = ef H f := by
  rw [mul_comm, indicator_mul_extendByZero le_rfl]
lemma solZ (x : Γ) : Group.IsSolvable (zpowers x) := inferInstance
lemma isSolvable_of_isPGroup {p : ℕ} (hp : p.Prime) {Q : Subgroup Γ} (h : IsPGroup p Q) : Group.IsSolvable Q := by
  haveI := Fact.mk hp
  haveI := h.isNilpotent
  infer_instance
variable (D : Dat Γ ⊥ A)
lemma r_r {H H' : Subgroup Γ} (l : H' ≤ H) (b : A) : D.r H' (D.r H b) = D.r H' b := by
  simp only [Dat.r]; rw [← mul_assoc, ← map_mul, ind_ind l]
lemma cl_ef_mul_r (H : Subgroup Γ) (f : Γ → ℂˣ) (b : A) : D.cl (ef H f) * D.r H b = D.cl (ef H f) * b := by
  simp only [Dat.r]; rw [← mul_assoc, ← map_mul, ef_mul_ind1]
lemma restrict_cl_extendByZero_mul {H H' : Subgroup Γ} (l : H' ≤ H) (f : Γ → ℂˣ) (b : A) :
    D.r H' (D.cl (ef H f) * b) = D.cl (ef H' f) * b := by
  simp only [Dat.r]; rw [← mul_assoc, ← map_mul, indicator_mul_extendByZero l]
lemma act_r (g : Γ) (H : Subgroup Γ) (b : A) : D.act g (D.r H b) = D.r (cj g H) (D.act g b) := by
  simp only [Dat.r]; rw [map_mul, D.act_cl]; congr 2; funext x; simp [subgroupIndicator₂, mem_conjSubgroup_iff₇]
lemma act_cl_extendByZero_mul (g : Γ) (H : Subgroup Γ) (f : Γ → ℂˣ) (b : A) :
    D.act g (D.cl (ef H f) * b) = D.cl (ef (cj g H) fun x => f (g⁻¹ * x * g)) * D.act g b := by
  rw [map_mul, D.act_cl]; congr 2; funext x; simp [ef, mem_conjSubgroup_iff₇]
def G (a : A) (H : Subgroup Γ) (b : A) : Prop := D.r H b ∈ D.T H a
def R (H : Subgroup Γ) (f : Γ → ℂˣ) (b b' : A) : Prop := D.r H b = D.cl (ef H f) * b'
def rat (b b' : A) (x : Γ) : ℂˣ :=
  if h : ∃ f, IsMultiplicativeOn (zpowers x) f ∧ R D (zpowers x) f b b' then h.choose x else 1
variable {D} {a : A}
lemma R.mono {H H' : Subgroup Γ} {f : Γ → ℂˣ} {b b' : A} (h : R D H f b b') (l : H' ≤ H) : R D H' f b b' := by
  unfold R at *; rw [← r_r D l, h, restrict_cl_extendByZero_mul D l]
lemma T_G {H : Subgroup Γ} {b : A} (h : b ∈ D.T H a) : G D a H b := by
  unfold G; rw [show D.r H b = b from D.supp H b h.1]; exact h
lemma G.mono (hB : Bas) (ha : a ∈ D.C ⊥) {H H' : Subgroup Γ} {b : A} (h : G D a H b) (l : H' ≤ H) : G D a H' b := by
  have h1 := ((hB Γ ⊥ A D).2.2.2.2.2.2.2.1 H' H bot_le l).1 _ h.1 (by rw [h.2]; exact ha)
  rw [r_r D l] at h1
  refine ⟨h1, ?_⟩
  rw [r_r D bot_le, ← r_r D (bot_le : ⊥ ≤ H)]; exact h.2
lemma act_mem_T_conjSubgroup (hi : D.Inv ⊤ a) {H : Subgroup Γ} {b : A} (h : b ∈ D.T H a) (g : Γ) : D.act g b ∈ D.T (cj g H) a := by
  refine ⟨D.conj H g b h.1, ?_⟩
  have := act_r D g ⊥ b
  rw [h.2, hi g trivial, show cj g (⊥ : Subgroup Γ) = ⊥ from Subgroup.map_bot _] at this
  exact this.symm
lemma G.cj (hi : D.Inv ⊤ a) {H : Subgroup Γ} {b : A} (h : G D a H b) (g : Γ) : G D a (cj g H) (D.act g b) := by
  unfold G; rw [← act_r]; exact act_mem_T_conjSubgroup hi h g
lemma cl_extendByZero_mul_mem_T {H : Subgroup Γ} {b : A} (h : b ∈ D.T H a) {f : Γ → ℂˣ} (hf : IsMultiplicativeOn H f) : D.cl (ef H f) * b ∈ D.T H a := by
  refine ⟨D.tw H _ (by rw [← hf.ec]; exact D.art H _) ?_ b h.1, ?_⟩
  · rw [D.u_cl]; simp [ef, hf.one]
  · rw [restrict_cl_extendByZero_mul D bot_le, ← h.2, Dat.r]; congr 2; funext x
    by_cases hx : x = 1 <;> simp [ef, subgroupIndicator₂, hx, hf.one]
section
variable (hB : Bas) (hT : Tors) (ha : a ∈ D.C ⊥) (hi : D.Inv ⊤ a)
include hB hT ha
lemma rat_eq {H : Subgroup Γ} {b b' : A} (h : G D a H b) (h' : G D a H b') {f : Γ → ℂˣ} (hf : IsMultiplicativeOn H f)
    (hr : R D H f b b') {x : Γ} (hx : x ∈ H) : rat D b b' x = f x := by
  have l : zpowers x ≤ H := zpowers_le_of_mem hx
  have e : ∃ f, IsMultiplicativeOn (zpowers x) f ∧ R D (zpowers x) f b b' := ⟨f, hf.mono l, hr.mono l⟩
  rw [rat, dif_pos e]
  obtain ⟨m, k⟩ := e.choose_spec
  have := (hT Γ A D _ (solZ x) a ha _ (h.mono hB ha l) _ (h'.mono hB ha l)).unique (y₁ := m.hom)
    (y₂ := (hf.mono l).hom) (by rw [IsMultiplicativeOn.ec, cl_ef_mul_r]; exact k) (by rw [IsMultiplicativeOn.ec, cl_ef_mul_r]; exact hr.mono l)
  exact DFunLike.congr_fun this ⟨x, mem_zpowers x⟩
lemma rat_R {H : Subgroup Γ} (hs : Group.IsSolvable H) {b b' : A} (h : G D a H b) (h' : G D a H b') :
    IsMultiplicativeOn H (rat D b b') ∧ R D H (rat D b b') b b' := by
  obtain ⟨ψ, hψ, -⟩ := hT Γ A D H hs a ha _ h _ h'
  let f : Γ → ℂˣ := fun x => if h : x ∈ H then ψ ⟨x, h⟩ else 1
  have hf : IsMultiplicativeOn H f := fun x hx y hy => by
    simp only [f, dif_pos hx, dif_pos hy, dif_pos (H.mul_mem hx hy)]; rw [← map_mul]; rfl
  have e : ec H ψ = ef H f := by
    funext x; by_cases hx : x ∈ H <;> simp [NonSolubleDescent.ec, e0, ef, hx, f]
  have hr : R D H f b b' := by rw [e, cl_ef_mul_r] at hψ; exact hψ
  have k := fun x hx => rat_eq hB hT ha h h' hf hr (x := x) hx
  refine ⟨fun x hx y hy => by rw [k x hx, k y hy, k _ (H.mul_mem hx hy), hf x hx y hy], ?_⟩
  have : ef H (rat D b b') = ef H f := by
    funext x; by_cases hx : x ∈ H <;> simp [ef, hx, k]
  unfold R; rw [this]; exact hr
lemma rat_trans {x : Γ} {b b' b'' : A} (h : G D a (zpowers x) b) (h' : G D a (zpowers x) b')
    (h'' : G D a (zpowers x) b'') : rat D b b'' x = rat D b b' x * rat D b' b'' x := by
  obtain ⟨m1, r1⟩ := rat_R hB hT ha (solZ x) h h'
  obtain ⟨m2, r2⟩ := rat_R hB hT ha (solZ x) h' h''
  refine rat_eq hB hT ha h h'' (f := rat D b b' * rat D b' b'') ?_ ?_ (mem_zpowers x)
  · intro y hy z hz
    simp only [Pi.mul_apply, m1 y hy z hz, m2 y hy z hz]; exact mul_mul_mul_comm _ _ _ _
  · unfold R at *; rw [r1, ← cl_ef_mul_r, r2, ← mul_assoc, ← map_mul, ef_mul_ef]
include hi
lemma rat_act_conj {x : Γ} {b b' : A} (h : G D a (zpowers x) b) (h' : G D a (zpowers x) b') (g : Γ) :
    rat D (D.act g b) (D.act g b') (g * x * g⁻¹) = rat D b b' x := by
  obtain ⟨m1, r1⟩ := rat_R hB hT ha (solZ x) h h'
  rw [rat_eq hB hT ha (h.cj hi g) (h'.cj hi g) (f := fun y => rat D b b' (g⁻¹ * y * g)) ?_ ?_
    (mem_conjSubgroup_iff₇.2 (by simp [mul_assoc]))]
  · simp [mul_assoc]
  · intro y hy z hz
    simp only []
    rw [← m1 _ (mem_conjSubgroup_iff₇.1 hy) _ (mem_conjSubgroup_iff₇.1 hz)]; congr 1; group
  · unfold R at *; rw [← act_r, r1, act_cl_extendByZero_mul]
end
lemma ex_m {p : ℕ} (hp : p.Prime) [Fact p.Prime] (P : Sylow p Γ) [Fintype (Γ ⧸ (P : Subgroup Γ))] :
    ∃ m : ℕ, ∀ Q : Subgroup Γ, IsPGroup p Q → ∀ x ∈ Q, x ^ (Fintype.card (Γ ⧸ (P : Subgroup Γ)) * m) = x := by
  have hn : Fintype.card (Γ ⧸ (P : Subgroup Γ)) = (P : Subgroup Γ).index := by
    rw [Subgroup.index, Nat.card_eq_fintype_card]
  have hc : ((P : Subgroup Γ).index).Coprime (Nat.card P) := P.card_coprime_index.symm
  have h1 := Nat.ModEq.pow_totient hc
  have h0 : 0 < Nat.totient (Nat.card P) := Nat.totient_pos.2 Nat.card_pos
  refine ⟨(P : Subgroup Γ).index ^ (Nat.totient (Nat.card P) - 1), fun Q hQ x hx => ?_⟩
  obtain ⟨S, hS⟩ := hQ.exists_le_sylow
  have h2 : x ^ Nat.card P = 1 := by
    rw [P.card_eq_multiplicity, ← S.card_eq_multiplicity]
    have := pow_card_eq_one' (x := (⟨x, hS hx⟩ : (S : Subgroup Γ)))
    exact congrArg Subtype.val this
  rw [hn, ← pow_succ', Nat.sub_add_cancel h0]
  conv_rhs => rw [← pow_one x]
  exact pow_eq_pow_iff_modEq.2 (h1.of_dvd (orderOf_dvd_of_pow_eq_one h2))
lemma ex_s (hi : D.Inv ⊤ a) (P : Subgroup Γ) {s : A} (hs : s ∈ D.T P a) : ∃ σ : Γ ⧸ P → A,
    (∀ c, G D a (MulAction.stabilizer Γ c) (σ c)) ∧ ∀ g c, σ (g • c) = D.act g (σ c) := by
  refine ⟨fun c => D.act c.out s, fun c => ?_, fun g c => ?_⟩
  · have : MulAction.stabilizer Γ c = cj c.out P := by
      conv_lhs => rw [show c = c.out • ((1 : Γ) : Γ ⧸ P) by simp]
      rw [MulAction.stabilizer_smul_eq_stabilizer_map_conj, MulAction.stabilizer_quotient]; rfl
    rw [this]; exact (T_G hs).cj hi _
  · obtain ⟨h, e⟩ := QuotientGroup.mk_out_eq_mul P (g * c.out)
    have : g • c = ((g * c.out : Γ) : Γ ⧸ P) := (MulAction.Quotient.mk_smul_out P g c).symm
    simp only []
    rw [this, e, map_mul, map_mul, AlgEquiv.mul_apply, AlgEquiv.mul_apply, D.inv P s hs.1 h h.2]
end SylowEquivariantSections
open SylowEquivariantSections Subgroup in
theorem st4 (hB : Bas) (hT : Tors) (hN : OrbitTransferSum) : DescentFromPGroups := by
  intro Γ _ _ A _ _ D a ha hi p hp hne
  haveI := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p Γ) := inferInstance
  obtain ⟨s, hs⟩ := hne P P.isPGroup'
  obtain ⟨σ, hσ, hσg⟩ := ex_s hi _ hs
  letI : Fintype (Γ ⧸ (P : Subgroup Γ)) := Fintype.ofFinite _
  obtain ⟨m, hm⟩ := ex_m hp P
  obtain ⟨nm, n1, n2, n3, n4⟩ := hN Γ (Γ ⧸ (P : Subgroup Γ))
  have gz : ∀ c (x : Γ), x • c = c → G D a (zpowers x) (σ c) := fun c x h =>
    (hσ c).mono hB ha (zpowers_le_of_mem h)
  have coc : ∀ (Q : Subgroup Γ) u, IsPGroup p Q → G D a Q u → D.Inv Q u → Coc Q (fun c => rat D (σ c) u) := by
    intro Q u hQ hu hiu
    refine ⟨fun c x hx y hy ex ey => ?_, fun c q hq x hx ex => ?_⟩
    · exact (rat_R hB hT ha (H := Q ⊓ MulAction.stabilizer Γ c) (isSolvable_of_isPGroup hp (hQ.to_le inf_le_left))
        ((hσ c).mono hB ha inf_le_right) (hu.mono hB ha inf_le_left)).1 x ⟨hx, ex⟩ y ⟨hy, ey⟩
    · have := rat_act_conj hB hT ha hi (gz c x ex) (hu.mono hB ha (zpowers_le_of_mem hx)) q
      rw [hiu q hq, ← hσg] at this
      exact this
  have cocz : ∀ (Q : Subgroup Γ) u, IsPGroup p Q → G D a Q u → D.Inv Q u → ∀ x ∈ Q,
      Coc (zpowers x) (fun c => rat D (σ c) u) := fun Q u hQ hu hiu x hx =>
    have l := zpowers_le_of_mem hx
    coc _ u (hQ.to_le l) (hu.mono hB ha l) fun h hh => hiu h (l hh)
  let tw : Subgroup Γ → A → A := fun Q u => D.cl (ef Q (nm (fun c => rat D (σ c) u) ^ m)) * u
  have indep : ∀ (Q : Subgroup Γ) u u', IsPGroup p Q → G D a Q u → D.Inv Q u → G D a Q u' → tw Q u = tw Q u' := by
    intro Q u u' hQ hu hiu hu'
    obtain ⟨m1, r1⟩ := rat_R hB hT ha (isSolvable_of_isPGroup hp hQ) hu' hu
    simp only [tw]
    rw [← cl_ef_mul_r D Q _ u', r1, ← mul_assoc, ← map_mul, ef_mul_ef]
    congr 2; funext x
    by_cases hx : x ∈ Q
    · have e1 := n4 (fun c => rat D (σ c) u) ((fun c => rat D (σ c) u') * fun c => rat D u' u) x 1
        (cocz Q u hQ hu hiu x hx) (fun c j ex => by
          have l := zpowers_le_of_mem (Q.pow_mem hx j)
          simpa using (rat_trans hB hT ha (gz c _ ex) (hu'.mono hB ha l) (hu.mono hB ha l)).symm)
      rw [n2, n3 (fun c => rat D u' u) _ (rat D u' u x) (fun c j _ => by simpa using m1.pow hx j)] at e1
      simp only [one_mul, inv_one, mul_one] at e1
      simp only [ef, if_pos hx, Pi.pow_apply, Pi.mul_apply]
      rw [← e1, mul_pow, ← pow_mul, ← m1.pow hx, hm Q hQ x hx]
    · simp [ef, hx]
  choose! u hu using hne
  refine ⟨fun Q => tw Q (u Q), fun Q hQ => ?_⟩
  have g1 := T_G (hu Q hQ)
  have i1 : D.Inv Q (u Q) := D.inv Q _ (hu Q hQ).1
  refine ⟨cl_extendByZero_mul_mem_T (hu Q hQ) fun x hx y hy => ?_, fun Q' l => ?_, fun g => ?_⟩
  · simp only [Pi.pow_apply]; rw [n1 Q _ (coc Q _ hQ g1 i1) x hx y hy, mul_pow]
  · have hQ' := hQ.to_le l
    simp only []
    rw [indep Q' _ (u Q) hQ' (T_G (hu Q' hQ')) (D.inv Q' _ (hu Q' hQ').1) (g1.mono hB ha l)]
    exact restrict_cl_extendByZero_mul D l _ _
  · have hQ' : IsPGroup p (cj g Q) := hQ.map _
    simp only []
    rw [indep _ _ (D.act g (u Q)) hQ' (T_G (hu _ hQ')) (D.inv _ _ (hu _ hQ').1) (g1.cj hi g)]
    simp only [tw]
    rw [act_cl_extendByZero_mul]
    congr 2; funext y
    by_cases hy : y ∈ cj g Q
    · have hx := mem_conjSubgroup_iff₇.1 hy
      have e1 := n4 (fun c => rat D (σ c) (u Q)) (fun c => rat D (σ c) (D.act g (u Q))) _ g
        (cocz Q _ hQ g1 i1 _ hx) (fun c j ex => by
          simp only [hσg]
          exact rat_act_conj hB hT ha hi (gz c _ ex) (g1.mono hB ha (zpowers_le_of_mem (Q.pow_mem hx j))) g)
      rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group] at e1
      simp only [ef, if_pos hy, Pi.pow_apply, e1]
    · simp [ef, hy]
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace AbstractDescent

lemma mem_conjSubgroup {Γ : Type} [Group Γ] {g x : Γ} {H : Subgroup Γ} : x ∈ cj g H ↔ g⁻¹ * x * g ∈ H := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [mul_assoc] using hy
  · intro h
    exact ⟨_, h, by simp [mul_assoc]⟩

structure Ax (Γ G : Type) [Group Γ] [Fintype Γ] [CommGroup G] where
  act : Γ → G →* G
  act_mul : ∀ g h x, act (g * h) x = act g (act h x)
  B : Subgroup Γ → Subgroup G
  S : Subgroup Γ → Set G
  B_bot : ∀ x, x ∈ B ⊥
  B_transfer : ∀ H' H : Subgroup Γ, H' ≤ H → ∀ β ∈ B H',
    ∏ q : H ⧸ H'.subgroupOf H, act ((q.out : H) : Γ) β ∈ B H
  S_inv : ∀ H, ∀ χ ∈ S H, ∀ h ∈ H, act h χ = χ
  S_tw : ∀ H, ∀ χ ∈ S H, ∀ β ∈ B H, β * χ ∈ S H
  S_diff : ∀ H, PP H → ∀ χ ∈ S H, ∀ χ' ∈ S H, ∃ β ∈ B H, χ = β * χ'
  S_res : ∀ H' H, H' ≤ H → ∀ χ ∈ S H, χ ∈ S H'
  Act_mem_conjSubgroup_set : ∀ H g, ∀ χ ∈ S H, act g χ ∈ S (cj g H)
  S_bot : ∀ χ, χ ∈ S ⊥
  S_ne : ∀ P, PP P → (S P).Nonempty

namespace Ax
variable {Γ G : Type} [Group Γ] [Fintype Γ] [CommGroup G] (X : Ax Γ G)

lemma pow_card_mem (H : Subgroup Γ) (χ : G) (h : ∀ x ∈ H, X.act x χ = χ) :
    χ ^ Nat.card H ∈ X.B H := by
  have h1 := X.B_transfer ⊥ H bot_le χ (X.B_bot χ)
  have e : ∏ q : H ⧸ (⊥ : Subgroup Γ).subgroupOf H, X.act ((q.out : H) : Γ) χ = χ ^ Nat.card H := by
    rw [Finset.prod_congr rfl (fun q _ => h _ (q.out).2), Finset.prod_const, Finset.card_univ,
      ← Nat.card_eq_fintype_card, Subgroup.bot_subgroupOf]
    congr 1
    exact Subgroup.index_bot
  rwa [e] at h1

lemma orbit_prod (P : Subgroup Γ) {Ω : Type} [Fintype Ω] [MulAction P Ω] (f : Ω → G)
    (hf : ∀ (x : P) ω, f (x • ω) = X.act x (f ω))
    (hB : ∀ ω, f ω ∈ X.B ((MulAction.stabilizer P ω).map P.subtype)) : ∏ ω, f ω ∈ X.B P := by
  rw [← Finset.prod_fiberwise Finset.univ (fun ω => (Quotient.mk (MulAction.orbitRel P Ω) ω)) f]
  refine Subgroup.prod_mem _ fun o _ => ?_
  induction o using Quotient.inductionOn with
  | h ω0 =>
  have hH : ∀ x : P, x ∈ ((MulAction.stabilizer P ω0).map P.subtype).subgroupOf P ↔ x • ω0 = ω0 := by
    intro x
    rw [Subgroup.mem_subgroupOf]
    constructor
    · rintro ⟨y, hy, e⟩
      have e2 : y = x := Subtype.ext e
      exact e2 ▸ hy
    · intro h
      exact ⟨x, h, rfl⟩
  have key : ∏ q : P ⧸ ((MulAction.stabilizer P ω0).map P.subtype).subgroupOf P,
      X.act ((q.out : P) : Γ) (f ω0) =
      ∏ ω with Quotient.mk (MulAction.orbitRel P Ω) ω = Quotient.mk (MulAction.orbitRel P Ω) ω0, f ω := by
    refine Finset.prod_bij (fun q _ => (q.out : P) • ω0) ?_ ?_ ?_ ?_
    · intro q _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact Quotient.sound ⟨_, rfl⟩
    · intro q _ q' _ h
      rw [← QuotientGroup.out_eq' q, ← QuotientGroup.out_eq' q', QuotientGroup.eq, hH, mul_smul]
      rw [← h, inv_smul_smul]
    · intro ω hω
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hω
      obtain ⟨x, rfl⟩ : ω ∈ MulAction.orbit P ω0 := Quotient.exact hω
      refine ⟨(x : P ⧸ ((MulAction.stabilizer P ω0).map P.subtype).subgroupOf P), Finset.mem_univ _, ?_⟩
      have h2 := QuotientGroup.eq.mp (QuotientGroup.out_eq' (x : P ⧸ ((MulAction.stabilizer P ω0).map P.subtype).subgroupOf P))
      rw [hH, mul_smul, inv_smul_eq_iff] at h2
      exact h2.symm
    · intro q _
      exact (hf _ _).symm
  rw [← key]
  exact X.B_transfer _ P (Subgroup.map_subtype_le _) _ (hB ω0)

lemma F_mk (P : Subgroup Γ) (χ : G) (h : ∀ x ∈ P, X.act x χ = χ) (g : Γ) :
    X.act (g : Γ ⧸ P).out χ = X.act g χ := by
  have h1 : g⁻¹ * (g : Γ ⧸ P).out ∈ P := QuotientGroup.eq.mp (QuotientGroup.out_eq' _).symm
  have h2 : (g : Γ ⧸ P).out = g * (g⁻¹ * (g : Γ ⧸ P).out) := by group
  rw [h2, X.act_mul, h _ h1]

lemma key (P : Subgroup Γ) (hP : PP P) (χ : G) (h0 : χ ∈ X.S P) :
    ∏ q : Γ ⧸ P, X.act q.out χ * χ⁻¹ ∈ X.B P := by
  have hi := X.S_inv P χ h0
  refine X.orbit_prod P (fun q : Γ ⧸ P => X.act q.out χ * χ⁻¹) ?_ ?_
  · intro x ω
    induction ω using QuotientGroup.induction_on with
    | H g =>
    have e : x • (g : Γ ⧸ P) = (((x : Γ) * g : Γ) : Γ ⧸ P) := rfl
    simp only [e]
    rw [X.F_mk P χ hi, X.F_mk P χ hi, map_mul, X.act_mul, map_inv, hi _ x.2]
  · intro ω
    induction ω using QuotientGroup.induction_on with
    | H g =>
    have hle : (MulAction.stabilizer P (g : Γ ⧸ P)).map P.subtype ≤ P := Subgroup.map_subtype_le _
    have hle2 : (MulAction.stabilizer P (g : Γ ⧸ P)).map P.subtype ≤ cj g P := by
      rintro _ ⟨y, hy, rfl⟩
      rw [mem_conjSubgroup]
      have e : (((y : Γ) * g : Γ) : Γ ⧸ P) = (g : Γ ⧸ P) := hy
      have h3 := QuotientGroup.eq.mp e.symm
      simpa [mul_assoc] using h3
    have hPP : PP ((MulAction.stabilizer P (g : Γ ⧸ P)).map P.subtype) := by
      obtain ⟨p, hp, hq⟩ := hP
      exact ⟨p, hp, hq.to_le hle⟩
    obtain ⟨β, hβ, e⟩ := X.S_diff _ hPP _ (X.S_res _ _ hle2 _ (X.Act_mem_conjSubgroup_set P g χ h0)) χ (X.S_res _ _ hle _ h0)
    show X.act (g : Γ ⧸ P).out χ * χ⁻¹ ∈ _
    rw [X.F_mk P χ hi, e, mul_inv_cancel_right]
    exact hβ

lemma perPrime (p : ℕ) (hp : p.Prime) : ∃ ν, (∀ g, X.act g ν = ν) ∧ (∀ Q : Subgroup Γ, IsPGroup p Q → ν ∈ X.S Q) ∧
    ∀ Q : Subgroup Γ, (Nat.card Q).Coprime p → ν ∈ X.B Q := by
  have := Fact.mk hp
  obtain ⟨P⟩ : Nonempty (Sylow p Γ) := inferInstance
  have hPP : PP (P : Subgroup Γ) := ⟨p, hp, P.isPGroup'⟩
  obtain ⟨χ, h0⟩ := X.S_ne _ hPP
  have hi := X.S_inv _ χ h0
  obtain ⟨N, hN⟩ : ∃ N, N = ∏ q : Γ ⧸ (P : Subgroup Γ), X.act q.out χ := ⟨_, rfl⟩
  have hInvariantUnderN : ∀ g, X.act g N = N := by
    intro g
    rw [hN, map_prod]
    refine Fintype.prod_equiv (MulAction.toPerm g) _ _ ?_
    intro q
    induction q using QuotientGroup.induction_on with
    | H x =>
    have e : MulAction.toPerm g (x : Γ ⧸ (P : Subgroup Γ)) = ((g * x : Γ) : Γ ⧸ (P : Subgroup Γ)) := rfl
    rw [e, X.F_mk _ χ hi, X.F_mk _ χ hi, X.act_mul]
  obtain ⟨i, hidx⟩ : ∃ i, i = (P : Subgroup Γ).index := ⟨_, rfl⟩
  obtain ⟨m, hm⟩ : ∃ m, m = Nat.card (P : Subgroup Γ) := ⟨_, rfl⟩
  have hc : Nat.Coprime m i := by rw [hm, hidx]; exact P.card_coprime_index
  have hc2 : IsCoprime ((i : ℤ) ^ 2) (m : ℤ) :=
    IsCoprime.pow_left (Nat.isCoprime_iff_coprime.mpr hc.symm)
  obtain ⟨a, b, hab⟩ := hc2
  have hβ : N * (χ ^ i)⁻¹ ∈ X.B P := by
    have h1 := X.key _ hPP χ h0
    rw [Finset.prod_mul_distrib, Finset.prod_const, ← hN, Finset.card_univ,
      ← Nat.card_eq_fintype_card] at h1
    have e : Nat.card (Γ ⧸ (P : Subgroup Γ)) = i := hidx.symm
    rw [e, inv_pow] at h1
    exact h1
  have hχm := X.pow_card_mem _ χ hi
  rw [← hm] at hχm
  have hmain : N ^ (a * i) ∈ X.S P := by
    have e : N ^ (a * i) = ((N * (χ ^ i)⁻¹) ^ (a * i) * (χ ^ m) ^ (-b)) * χ := by
      have e1 : (a * i) * i = 1 - b * m := by linear_combination hab
      have e2 : N ^ (a * i) = (N * (χ ^ i)⁻¹) ^ (a * i) * (χ ^ i) ^ (a * i) := by
        rw [← mul_zpow, inv_mul_cancel_right]
      rw [e2, mul_assoc]
      congr 1
      rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add_one]
      congr 1
      linear_combination hab
    rw [e]
    exact X.S_tw _ _ h0 _ ((X.B P).mul_mem ((X.B P).zpow_mem hβ _) ((X.B P).zpow_mem hχm _))
  refine ⟨N ^ (a * i), fun g => by rw [map_zpow, hInvariantUnderN], ?_, ?_⟩
  · intro Q hQ
    obtain ⟨R, hQR⟩ := hQ.exists_le_sylow
    obtain ⟨g, hg⟩ := MulAction.exists_smul_eq Γ P R
    have hle : Q ≤ cj g (P : Subgroup Γ) := by
      intro x hx
      have h1 : x ∈ (R : Subgroup Γ) := hQR hx
      rw [← hg, Sylow.coe_subgroup_smul, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at h1
      rw [mem_conjSubgroup]
      simpa [MulAut.smul_def, mul_assoc] using h1
    have h2 := X.Act_mem_conjSubgroup_set _ g _ hmain
    rw [map_zpow, hInvariantUnderN] at h2
    exact X.S_res _ _ hle _ h2
  · intro Q hQ
    have hdvd : Nat.card Q ∣ m * i := by
      rw [hm, hidx, Subgroup.card_mul_index]
      exact Subgroup.card_subgroup_dvd_card Q
    have hcm : (Nat.card Q).Coprime m := by
      obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp P.isPGroup'
      rw [hm, hk]
      exact hQ.pow_right k
    obtain ⟨t, ht⟩ := hcm.dvd_of_dvd_mul_left hdvd
    have e : N ^ (a * i) = (N ^ Nat.card Q) ^ (a * t) := by
      rw [ht, ← zpow_natCast, ← zpow_mul]
      congr 1
      push_cast
      ring
    rw [e]
    exact (X.B Q).zpow_mem (X.pow_card_mem _ _ fun x _ => hInvariantUnderN x) _

theorem main : ∃ χ, (∀ g, X.act g χ = χ) ∧ ∀ P, PP P → χ ∈ X.S P := by
  choose! ν h1 h2 h3 using fun p (hp : p.Prime) => X.perPrime p hp
  refine ⟨∏ p ∈ (Nat.card Γ).primeFactors, ν p, ?_, ?_⟩
  · intro g
    rw [map_prod]
    exact Finset.prod_congr rfl fun p hp => h1 p (Nat.prime_of_mem_primeFactors hp) g
  · rintro P ⟨p, hp, hP⟩
    have := Fact.mk hp
    obtain ⟨k, hk⟩ := IsPGroup.iff_card.mp hP
    by_cases hs : p ∈ (Nat.card Γ).primeFactors
    · rw [← Finset.mul_prod_erase _ ν hs, mul_comm]
      refine X.S_tw _ _ (h2 p hp P hP) _ (Subgroup.prod_mem _ fun p' hp' => ?_)
      obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hp'
      have hp'' := Nat.prime_of_mem_primeFactors hmem
      refine h3 p' hp'' P ?_
      rw [hk]
      exact Nat.Coprime.pow_left k ((Nat.coprime_primes hp hp'').mpr (Ne.symm hne))
    · have hk0 : k = 0 := by
        by_contra h0
        apply hs
        have hd : p ∣ Nat.card Γ :=
          (dvd_pow_self p h0).trans (hk ▸ Subgroup.card_subgroup_dvd_card P)
        exact Nat.mem_primeFactors.mpr ⟨hp, hd, Nat.card_pos.ne'⟩
      have hb : P = ⊥ := by
        rw [hk0, pow_zero] at hk
        exact Subgroup.eq_bot_of_card_eq P hk
      rw [hb]
      exact X.S_bot _

end Ax
end AbstractDescent
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace AbstractDescent
section conc

lemma conjSubgroup_bot {Γ : Type} [Group Γ] (g : Γ) : cj g (⊥ : Subgroup Γ) = ⊥ := Subgroup.map_bot _

variable {Γ : Type} [Group Γ] [Fintype Γ] {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ ⊥ A)

lemma cl_indicator_bot_mul (H : Subgroup Γ) : D.cl (subgroupIndicator₂ ⊥) * D.cl (subgroupIndicator₂ H) = D.cl (subgroupIndicator₂ ⊥) := by
  rw [← map_mul]
  congr 1
  funext x
  by_cases h : x = 1
  · subst h
    simp [subgroupIndicator₂, H.one_mem]
  · simp [subgroupIndicator₂, h]

lemma e_act (g : Γ) : D.act g (D.cl (subgroupIndicator₂ ⊥)) = D.cl (subgroupIndicator₂ ⊥) := by
  have h : ∀ x : Γ, (g⁻¹ * x * g ∈ (⊥ : Subgroup Γ)) ↔ x ∈ (⊥ : Subgroup Γ) := by
    intro x
    rw [Subgroup.mem_bot, Subgroup.mem_bot]
    constructor
    · intro h
      have e : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
      rw [e, h]
      group
    · rintro rfl
      group
  rw [D.act_cl]
  congr 1
  funext x
  simp only [subgroupIndicator₂, h]

lemma e_st : D.st (D.cl (subgroupIndicator₂ ⊥)) = D.cl (subgroupIndicator₂ ⊥) := by
  rw [D.st_cl]
  congr 1
  funext x
  simp [subgroupIndicator₂]

lemma ee : D.cl (subgroupIndicator₂ ⊥) * D.cl (subgroupIndicator₂ ⊥) = D.cl (subgroupIndicator₂ ⊥) := cl_indicator_bot_mul D ⊥

lemma act_act (g h : Γ) (x : A) : D.act (g * h) x = D.act g (D.act h x) := by
  rw [map_mul]
  rfl

lemma solv {H : Subgroup Γ} (h : PP H) : Group.IsSolvable H := by
  obtain ⟨p, hp, h⟩ := h
  have := Fact.mk hp
  have := h.isNilpotent
  infer_instance

variable [hB : Fact Bas]

lemma b8 (H' H : Subgroup Γ) (hle : H' ≤ H) :
    (∀ a ∈ D.C H, D.r ⊥ a ∈ D.C ⊥ → D.r H' a ∈ D.C H') ∧ ∀ c ∈ D.X H, D.r H' c ∈ D.X H' :=
  ⟨((hB.out Γ ⊥ A D).2.2.2.2.2.2.2.1 H' H bot_le hle).1,
    ((hB.out Γ ⊥ A D).2.2.2.2.2.2.2.1 H' H bot_le hle).2.1⟩

lemma b9 (H : Subgroup Γ) : D.cl (subgroupIndicator₂ H) ∈ D.X H ∧
    (∀ c ∈ D.X H, D.st c ∈ D.X H ∧ ∀ c' ∈ D.X H, c * c' ∈ D.X H) ∧
    ∀ g, ∀ c ∈ D.X H, D.act g c ∈ D.X (cj g H) :=
  ⟨((hB.out Γ ⊥ A D).2.2.2.2.2.2.2.2 H).1, ((hB.out Γ ⊥ A D).2.2.2.2.2.2.2.2 H).2.2.1,
    ((hB.out Γ ⊥ A D).2.2.2.2.2.2.2.2 H).2.2.2⟩

instance grp : CommGroup (D.X ⊥) :=
  { mul := fun a b => ⟨a.1 * b.1, ((b9 D ⊥).2.1 a.1 a.2).2 b.1 b.2⟩
    mul_assoc := fun a b c => Subtype.ext (mul_assoc _ _ _)
    one := ⟨D.cl (subgroupIndicator₂ ⊥), (b9 D ⊥).1⟩
    one_mul := fun a => Subtype.ext (D.supp ⊥ a.1 a.2.1)
    mul_one := fun a => Subtype.ext ((mul_comm _ _).trans (D.supp ⊥ a.1 a.2.1))
    inv := fun a => ⟨D.st a.1, ((b9 D ⊥).2.1 a.1 a.2).1⟩
    inv_mul_cancel := fun a => Subtype.ext ((mul_comm _ _).trans (D.chr ⊥ a.1 a.2.1 a.2.2).2)
    mul_comm := fun a b => Subtype.ext (mul_comm _ _) }

lemma coe_mul (x y : D.X ⊥) : (x * y).1 = x.1 * y.1 := rfl
lemma coe_one : (1 : D.X ⊥).1 = D.cl (subgroupIndicator₂ ⊥) := rfl
lemma coe_inv (x : D.X ⊥) : (x⁻¹).1 = D.st x.1 := rfl

lemma coe_prod {ι : Type} (s : Finset ι) (f : ι → D.X ⊥) :
    (∏ x ∈ s, f x).1 = D.cl (subgroupIndicator₂ ⊥) * ∏ x ∈ s, (f x).1 := by
  induction s using Finset.induction_on with
  | empty => simp [coe_one]
  | insert x s hx ih =>
    rw [Finset.prod_insert hx, Finset.prod_insert hx, coe_mul, ih, mul_left_comm]

def actionOnBotHom (g : Γ) : D.X ⊥ →* D.X ⊥ where
  toFun x := ⟨D.act g x.1, by
    have h := (b9 D ⊥).2.2 g x.1 x.2
    rwa [conjSubgroup_bot] at h⟩
  map_one' := Subtype.ext (e_act D g)
  map_mul' x y := Subtype.ext (map_mul _ _ _)

lemma coe_act (g : Γ) (x : D.X ⊥) : (actionOnBotHom D g x).1 = D.act g x.1 := rfl

def RestrictedCharacterSubgroup (H : Subgroup Γ) : Subgroup (D.X ⊥) where
  carrier := {x | ∃ z ∈ D.X H, D.r ⊥ z = x.1}
  one_mem' := ⟨_, (b9 D H).1, cl_indicator_bot_mul D H⟩
  mul_mem' := by
    rintro x y ⟨z, hz, e⟩ ⟨z', hz', e'⟩
    refine ⟨z * z', ((b9 D H).2.1 z hz).2 z' hz', ?_⟩
    rw [coe_mul, ← e, ← e']
    simp only [Dat.r]
    rw [mul_mul_mul_comm, ee]
  inv_mem' := by
    rintro x ⟨z, hz, e⟩
    refine ⟨D.st z, ((b9 D H).2.1 z hz).1, ?_⟩
    rw [coe_inv, ← e]
    simp only [Dat.r]
    rw [map_mul, e_st]

def DescendingInvariantTwists (a : A) (H : Subgroup Γ) : Set (D.X ⊥) := {χ | D.Inv H χ.1 ∧ (D.T H (χ.1 * a)).Nonempty}

def ax (hT : Trans) (a : A) (ha : a ∈ D.C ⊥) (hinv : D.Inv ⊤ a)
    (hne : ∀ P, PP P → ∃ χ ∈ D.X ⊥, D.Inv P χ ∧ (D.T P (χ * a)).Nonempty) : Ax Γ (D.X ⊥) where
  act := actionOnBotHom D
  act_mul g h x := Subtype.ext (act_act D g h x.1)
  B := RestrictedCharacterSubgroup D
  S := DescendingInvariantTwists D a
  B_bot x := ⟨x.1, x.2, D.supp ⊥ _ x.2.1⟩
  B_transfer := by
    rintro H' H hle β ⟨c, hc, hcβ⟩
    obtain ⟨c', hc', hu, he⟩ := D.restrictCharacter H' H bot_le hle c hc.1 hc.2
    refine ⟨c', ⟨hc', hu⟩, ?_⟩
    rw [coe_prod]
    simp only [coe_act]
    rw [← hcβ]
    simp only [Dat.r]
    rw [← he, ← mul_assoc, ee]
  S_inv := fun H χ hχ h hh => Subtype.ext (hχ.1 h hh)
  S_tw := by
    rintro H χ ⟨hI, b, hbC, hbe⟩ β ⟨z, hz, hzβ⟩
    constructor
    · intro h hh
      rw [coe_mul, map_mul, hI h hh, ← hzβ]
      simp only [Dat.r]
      rw [map_mul, e_act, D.inv H z hz.1 h hh]
    · refine ⟨z * b, D.tw H z hz.1 hz.2 b hbC, ?_⟩
      rw [coe_mul, ← hzβ, mul_assoc, ← hbe]
      simp only [Dat.r]
      rw [mul_mul_mul_comm, ee]
  S_diff := by
    intro H hPP χ hχ χ' hχ'
    obtain ⟨b, hb⟩ := hχ.2
    obtain ⟨b', hb'⟩ := hχ'.2
    obtain ⟨z, hz, -, hzz⟩ := hT Γ A D H (solv hPP) a ha χ.1 χ.2 χ'.1 χ'.2 hχ.1 hχ'.1 b hb b' hb'
    exact ⟨⟨D.r ⊥ z, (b8 D ⊥ H bot_le).2 z hz⟩, ⟨z, hz, rfl⟩, Subtype.ext hzz.symm⟩
  S_res := by
    rintro H' H hle χ ⟨hI, b, hbC, hbe⟩
    have hC : χ.1 * a ∈ D.C ⊥ := D.tw ⊥ χ.1 χ.2.1 χ.2.2 a ha
    refine ⟨fun h hh => hI h (hle hh), D.r H' b, (b8 D H' H hle).1 b hbC (hbe ▸ hC), ?_⟩
    have e : D.r ⊥ (D.r H' b) = D.r ⊥ b := by
      simp only [Dat.r]
      rw [← mul_assoc, cl_indicator_bot_mul]
    exact e.trans hbe
  Act_mem_conjSubgroup_set := by
    rintro H g χ ⟨hI, b, hbC, hbe⟩
    refine ⟨?_, D.act g b, D.conj H g b hbC, ?_⟩
    · rintro _ ⟨h, hh, rfl⟩
      have e : (MulAut.conj g).toMonoidHom h * g = g * h := by simp
      show D.act _ (D.act g χ.1) = D.act g χ.1
      rw [← act_act, e, act_act, hI h hh]
    · have e : D.r ⊥ (D.act g b) = D.act g (D.r ⊥ b) := by
        simp only [Dat.r]
        rw [map_mul, e_act]
      rw [e, hbe, map_mul, hinv g (Subgroup.mem_top g)]
      rfl
  S_bot χ := by
    have hC : χ.1 * a ∈ D.C ⊥ := D.tw ⊥ χ.1 χ.2.1 χ.2.2 a ha
    refine ⟨fun h hh => ?_, χ.1 * a, hC, D.supp ⊥ _ hC⟩
    rw [Subgroup.mem_bot.mp hh, map_one]
    rfl
  S_ne P hP := by
    obtain ⟨χ, hχ, hI, hT'⟩ := hne P hP
    exact ⟨⟨χ, hχ⟩, hI, hT'⟩

end conc
end AbstractDescent

theorem st3 (hB : Bas) (hT : Trans) : UniformTwistDescendsToSubgroups := by
  intro Γ _ _ A _ _ D a ha hinv hne
  have := Fact.mk hB
  obtain ⟨χ, h1, h2⟩ := (AbstractDescent.ax D hT a ha hinv hne).main
  exact ⟨χ.1, χ.2, fun g _ => congrArg Subtype.val (h1 g), fun P hP => (h2 P hP).2⟩

end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace CyclicDescentStep

theorem key {G : Type} [CommGroup G] (t : G →* G) (κ : G) (p n : ℕ) (hc : n.Coprime p)
    (hprod : ∏ j ∈ Finset.range p, t^[j] κ = 1) (hn : ∃ ω, t ω = κ ^ n * ω) : ∃ μ, t μ = κ * μ := by
  let f : G →* G := t / MonoidHom.id G
  have hf : ∀ x, f x = t x / x := fun x => rfl
  have hj : ∀ j : ℕ, t^[j] κ / κ ∈ f.range := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      obtain ⟨y, hy⟩ := ih
      rw [hf] at hy
      refine ⟨t y * κ, ?_⟩
      rw [Function.iterate_succ_apply', hf, map_mul]
      have h2 : t (t y) / t y = t (t^[j] κ) / t κ := by rw [← map_div, hy, map_div]
      rw [mul_div_mul_comm, h2, div_mul_div_cancel]
  have hpp : κ ^ p ∈ f.range := by
    have := f.range.prod_mem (fun j (_ : j ∈ Finset.range p) => hj j)
    rw [Finset.prod_div_distrib, hprod, Finset.prod_const, Finset.card_range, one_div] at this
    exact (inv_mem_iff).1 this
  have hnn : κ ^ n ∈ f.range := by
    obtain ⟨ω, hω⟩ := hn
    exact ⟨ω, by rw [hf, hω]; simp⟩
  have hk : κ = (κ ^ n) ^ (Nat.gcdA n p) * (κ ^ p) ^ (Nat.gcdB n p) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, ← zpow_add, ← Nat.gcd_eq_gcd_ab, hc]
    simp
  have hm : κ ∈ f.range := by
    rw [hk]
    exact f.range.mul_mem (f.range.zpow_mem hnn _) (f.range.zpow_mem hpp _)
  obtain ⟨μ, hμ⟩ := hm
  exact ⟨μ, by rw [hf] at hμ; exact div_eq_iff_eq_mul.1 hμ⟩

variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A]

theorem x_one (hB : Bas) (D : Dat Γ N A) (H : Subgroup Γ) : D.cl (subgroupIndicator₂ H) ∈ D.X H :=
  ((hB Γ N A D).2.2.2.2.2.2.2.2 H).1
theorem x_st (hB : Bas) (D : Dat Γ N A) {H : Subgroup Γ} {c : A} (hc : c ∈ D.X H) : D.st c ∈ D.X H :=
  (((hB Γ N A D).2.2.2.2.2.2.2.2 H).2.2.1 c hc).1
theorem x_mul (hB : Bas) (D : Dat Γ N A) {H : Subgroup Γ} {c c' : A} (hc : c ∈ D.X H) (hc' : c' ∈ D.X H) :
    c * c' ∈ D.X H := (((hB Γ N A D).2.2.2.2.2.2.2.2 H).2.2.1 c hc).2 c' hc'
theorem e_mul (D : Dat Γ N A) {H : Subgroup Γ} {c : A} (hc : c ∈ D.X H) : D.cl (subgroupIndicator₂ H) * c = c :=
  D.supp H c hc.1
theorem mul_st (D : Dat Γ N A) {H : Subgroup Γ} {c : A} (hc : c ∈ D.X H) : c * D.st c = D.cl (subgroupIndicator₂ H) :=
  (D.chr H c hc.1 hc.2).2

def NormalisesSubgroup₅ (g : Γ) (H : Subgroup Γ) : Prop := ∀ x, g⁻¹ * x * g ∈ H ↔ x ∈ H

theorem conjSubgroup_eq_of_normalizes {g : Γ} {H : Subgroup Γ} (h : NormalisesSubgroup₅ g H) : cj g H = H := by
  ext x
  simp only [cj, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rw [← h]
    simpa [mul_assoc] using hy
  · intro hx
    exact ⟨g⁻¹ * x * g, (h x).2 hx, by simp [mul_assoc]⟩

theorem x_act (hB : Bas) (D : Dat Γ N A) {H : Subgroup Γ} {g : Γ} (h : NormalisesSubgroup₅ g H) {c : A} (hc : c ∈ D.X H) :
    D.act g c ∈ D.X H := by
  have := ((hB Γ N A D).2.2.2.2.2.2.2.2 H).2.2.2 g c hc
  rwa [conjSubgroup_eq_of_normalizes h] at this

theorem act_e (D : Dat Γ N A) {g : Γ} {H : Subgroup Γ} (h : NormalisesSubgroup₅ g H) :
    D.act g (D.cl (subgroupIndicator₂ H)) = D.cl (subgroupIndicator₂ H) := by
  rw [D.act_cl]
  congr 1
  funext x
  simp only [subgroupIndicator₂, h x]

theorem normalizes_of_step {p : ℕ} {H₁ H : Subgroup Γ} (hS : Step p H₁ H) {g : Γ} (hg : g ∈ H) : NormalisesSubgroup₅ g H₁ := by
  obtain ⟨_, _, hn, _⟩ := hS
  intro x
  constructor
  · intro hx
    have := hn g hg _ hx
    simpa [mul_assoc] using this
  · intro hx
    have := hn g⁻¹ (H.inv_mem hg) x hx
    simpa using this

theorem normalizes_bot (g : Γ) : NormalisesSubgroup₅ g (⊥ : Subgroup Γ) := by
  intro x
  simp only [Subgroup.mem_bot]
  constructor
  · intro h
    have : x = g * (g⁻¹ * x * g) * g⁻¹ := by group
    rw [this, h]
    simp
  · rintro rfl
    simp

instance xg [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) : CommGroup (D.X H) where
  mul a b := ⟨a.1 * b.1, x_mul Fact.out D a.2 b.2⟩
  one := ⟨_, x_one Fact.out D H⟩
  inv a := ⟨D.st a.1, x_st Fact.out D a.2⟩
  mul_assoc a b c := Subtype.ext (mul_assoc _ _ _)
  one_mul a := Subtype.ext (e_mul D a.2)
  mul_one a := Subtype.ext (by
    show a.1 * D.cl (subgroupIndicator₂ H) = a.1
    rw [mul_comm]; exact e_mul D a.2)
  inv_mul_cancel a := Subtype.ext (by
    show D.st a.1 * a.1 = D.cl (subgroupIndicator₂ H)
    rw [mul_comm]; exact mul_st D a.2)
  mul_comm a b := Subtype.ext (mul_comm _ _)

theorem coe_one [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) : ((1 : D.X H) : A) = D.cl (subgroupIndicator₂ H) := rfl
theorem coe_mul [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) (a b : D.X H) : ((a * b : D.X H) : A) = a.1 * b.1 := rfl

theorem coe_prod [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) (f : ℕ → D.X H) (m : ℕ) :
    ((∏ j ∈ Finset.range m, f j : D.X H) : A) = D.cl (subgroupIndicator₂ H) * ∏ j ∈ Finset.range m, (f j : A) := by
  induction m with
  | zero => simp [coe_one]
  | succ m ih => rw [Finset.prod_range_succ, Finset.prod_range_succ, coe_mul, ih, mul_assoc]

theorem coe_pow [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) (c : D.X H) (m : ℕ) :
    ((c ^ m : D.X H) : A) = D.cl (subgroupIndicator₂ H) * c.1 ^ m := by
  induction m with
  | zero => simp [coe_one]
  | succ m ih => rw [pow_succ, pow_succ, coe_mul, ih, mul_assoc]

def xt [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) (g : Γ) (h : NormalisesSubgroup₅ g H) : D.X H →* D.X H where
  toFun c := ⟨D.act g c.1, x_act Fact.out D h c.2⟩
  map_one' := Subtype.ext (act_e D h)
  map_mul' a b := Subtype.ext (map_mul (D.act g) a.1 b.1)

theorem coe_xt_eq_act [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) (g : Γ) (h : NormalisesSubgroup₅ g H) (c : D.X H) :
    ((xt D H g h c : D.X H) : A) = D.act g c.1 := rfl

theorem coe_iter [Fact Bas] (D : Dat Γ N A) (H : Subgroup Γ) (g : Γ) (h : NormalisesSubgroup₅ g H) (c : D.X H) (j : ℕ) :
    (((xt D H g h)^[j] c : D.X H) : A) = D.act (g ^ j) c.1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', coe_xt_eq_act, ih, pow_succ', map_mul, AlgEquiv.mul_apply]

theorem cob [Fact Bas] (D : Dat Γ N A) {H : Subgroup Γ} {τ : Γ} (h : NormalisesSubgroup₅ τ H) {κ ω : A} (hκ : κ ∈ D.X H)
    (hω : ω ∈ D.X H) {p n : ℕ} (hc : n.Coprime p)
    (hprod : ∏ j ∈ Finset.range p, D.act (τ ^ j) κ = D.cl (subgroupIndicator₂ H))
    (hn : D.act τ ω = κ ^ n * ω) : ∃ μ ∈ D.X H, D.act τ μ = κ * μ := by
  obtain ⟨μ, hμ⟩ := key (xt D H τ h) ⟨κ, hκ⟩ p n hc (by
    apply Subtype.ext
    rw [coe_prod, coe_one]
    simp only [coe_iter]
    rw [hprod]
    exact e_mul D (x_one Fact.out D H)) ⟨⟨ω, hω⟩, by
    apply Subtype.ext
    rw [coe_xt_eq_act, coe_mul, coe_pow, hn]
    show _ = D.cl (subgroupIndicator₂ H) * κ ^ n * ω
    rw [mul_comm (D.cl (subgroupIndicator₂ H)), mul_assoc, e_mul D hω]⟩
  exact ⟨μ.1, μ.2, congrArg Subtype.val hμ⟩

end CyclicDescentStep
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace CyclicDescentStep
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A]

theorem x_prod (hB : Bas) (D : Dat Γ N A) {H : Subgroup Γ} (f : ℕ → A) (hf : ∀ j, f j ∈ D.X H) (m : ℕ) (hm : 0 < m) :
    ∏ j ∈ Finset.range m, f j ∈ D.X H := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => simpa using hf 0
  | succ k ih =>
    rw [Finset.prod_range_succ]
    exact x_mul hB D (ih (by omega)) (hf _)

theorem act_pow (D : Dat Γ N A) {τ : Γ} {κ b : A} (h : D.act τ b = κ * b) (m : ℕ) :
    D.act (τ ^ m) b = (∏ j ∈ Finset.range m, D.act (τ ^ j) κ) * b := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ, map_mul, AlgEquiv.mul_apply, h, map_mul, ih, Finset.prod_range_succ]
    ring

theorem inv_gen (D : Dat Γ N A) {τ : Γ} {P₁ P : Subgroup Γ} {c : A} (h₁ : D.Inv P₁ c) (hτ : D.act τ c = c)
    (hg : ∀ h ∈ P, ∃ j : ℕ, ∃ x ∈ P₁, h = τ ^ j * x) : D.Inv P c := by
  have hj : ∀ j : ℕ, D.act (τ ^ j) c = c := by
    intro j
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, map_mul, AlgEquiv.mul_apply, hτ, ih]
  intro h hh
  obtain ⟨j, x, hx, rfl⟩ := hg h hh
  rw [map_mul, AlgEquiv.mul_apply, h₁ x hx, hj]

theorem e_idem (hB : Bas) (D : Dat Γ N A) (H : Subgroup Γ) : D.cl (subgroupIndicator₂ H) * D.cl (subgroupIndicator₂ H) = D.cl (subgroupIndicator₂ H) :=
  e_mul D (x_one hB D H)

theorem e_pow (hB : Bas) (D : Dat Γ N A) (H : Subgroup Γ) (m : ℕ) :
    D.cl (subgroupIndicator₂ H) ^ m * D.cl (subgroupIndicator₂ H) = D.cl (subgroupIndicator₂ H) := by
  induction m with
  | zero => simp
  | succ m ih => rw [pow_succ, mul_assoc, e_idem hB D H, ih]

theorem step (hB : Bas) (hG : CyclicQuotientStepsExist) (hF : Free) (hC : Cyc) (hS : SolvableGaloisCharacter) (hT : Trans) {Γ : Type} [Group Γ] [Fintype Γ]
    {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ ⊥ A) {a : A} (ha : a ∈ D.C ⊥) (hinv : D.Inv ⊤ a) (hCR : D.NonformalDescentInput a)
    {p : ℕ} (hp : p.Prime) {P₁ P : Subgroup Γ} (hP : IsPGroup p P) (hSt : Step p P₁ P)
    (IH : ∃ χ ∈ D.X ⊥, D.Inv P₁ χ ∧ (D.T P₁ (χ * a)).Nonempty) :
    ∃ χ ∈ D.X ⊥, D.Inv P χ ∧ (D.T P (χ * a)).Nonempty := by
  obtain ⟨χ₁, hχ₁, hI₁, b₁, hb₁'⟩ := IH
  have hb₁ := hb₁'.1
  have hrb : D.cl (subgroupIndicator₂ ⊥) * b₁ = χ₁ * a := hb₁'.2
  have : Fact p.Prime := ⟨hp⟩
  have solv : Group.IsSolvable P₁ := by
    have := (hP.to_le hSt.2.1).isNilpotent
    infer_instance
  obtain ⟨⟨τ, hτP, hτ₁⟩, hpow, hgen, -, -⟩ := (hG Γ).2.2.1 p P₁ P hSt
  have hnm := normalizes_of_step hSt hτP
  have hnmj : ∀ j : ℕ, NormalisesSubgroup₅ (τ ^ j) P₁ := fun j => normalizes_of_step hSt (P.pow_mem hτP j)
  have hb₂ : D.act τ b₁ ∈ D.T P₁ (D.act τ χ₁ * a) := by
    refine ⟨?_, ?_⟩
    · have := D.conj P₁ τ b₁ hb₁
      rwa [conjSubgroup_eq_of_normalizes hnm] at this
    · show D.cl (subgroupIndicator₂ ⊥) * D.act τ b₁ = _
      rw [← act_e D (normalizes_bot τ), ← map_mul, hrb, map_mul, hinv τ (Subgroup.mem_top _)]
  have hIτ : D.Inv P₁ (D.act τ χ₁) := by
    intro x hx
    have h1 : τ⁻¹ * x * τ ∈ P₁ := (hnm x).2 hx
    have h2 : D.act x (D.act τ χ₁) = D.act τ (D.act (τ⁻¹ * x * τ) χ₁) := by
      rw [← AlgEquiv.mul_apply, ← map_mul, ← AlgEquiv.mul_apply, ← map_mul]
      congr 2
      group
    rw [h2, hI₁ _ h1]
  obtain ⟨κ, hκ, hbk, hrk⟩ := hT Γ A D P₁ solv a ha _ (x_act hB D (normalizes_bot τ) hχ₁) _ hχ₁ hIτ hI₁ _ hb₂ _ hb₁'
  obtain ⟨ν, hνd⟩ : ∃ ν, ν = ∏ j ∈ Finset.range p, D.act (τ ^ j) κ := ⟨_, rfl⟩
  have hνX : ν ∈ D.X P₁ := by
    rw [hνd]
    exact x_prod hB D _ (fun j => x_act hB D (hnmj j) hκ) p hp.pos
  have hνb : ν * b₁ = b₁ := by
    rw [hνd, ← act_pow D hbk p]
    exact D.inv P₁ b₁ hb₁ _ (hpow τ hτP)
  have hνr : D.r ⊥ ν = D.cl (subgroupIndicator₂ ⊥) := by
    have ht := act_pow D (κ := D.r ⊥ κ) (b := χ₁) (τ := τ) hrk.symm p
    have h2 : D.act (τ ^ p) χ₁ = χ₁ := hI₁ _ (hpow τ hτP)
    have h3 : ∏ j ∈ Finset.range p, D.act (τ ^ j) (D.r ⊥ κ) = D.cl (subgroupIndicator₂ ⊥) ^ p * ν := by
      have h4 : ∀ j : ℕ, D.act (τ ^ j) (D.r ⊥ κ) = D.cl (subgroupIndicator₂ ⊥) * D.act (τ ^ j) κ := fun j => by
        show D.act (τ ^ j) (D.cl (subgroupIndicator₂ ⊥) * κ) = _
        rw [map_mul, act_e D (normalizes_bot _)]
      simp only [h4, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, hνd]
    have h4 : D.cl (subgroupIndicator₂ ⊥) ^ p * ν * χ₁ = χ₁ := by rw [← h3, ← ht, h2]
    have h5 := congrArg (· * D.st χ₁) h4
    rw [mul_assoc, mul_st D hχ₁] at h5
    show D.cl (subgroupIndicator₂ ⊥) * ν = _
    calc D.cl (subgroupIndicator₂ ⊥) * ν = (D.cl (subgroupIndicator₂ ⊥) ^ p * D.cl (subgroupIndicator₂ ⊥)) * ν := by rw [e_pow hB D ⊥]
      _ = D.cl (subgroupIndicator₂ ⊥) ^ p * (ν * D.cl (subgroupIndicator₂ ⊥)) := by ring
      _ = D.cl (subgroupIndicator₂ ⊥) := by rw [← mul_assoc]; exact h5
  obtain ⟨ψ, hψ⟩ := hS Γ A D P₁ solv ν hνX hνr
  have hψ1 : ψ = 1 := by
    refine hF Γ ⊥ A D P₁ bot_le b₁ hb₁ ?_ ψ ?_ ?_
    · show D.cl (subgroupIndicator₂ ⊥) * b₁ ∈ _
      rw [hrb]
      exact D.tw ⊥ χ₁ hχ₁.1 hχ₁.2 a ha
    · intro x hx
      have : x = 1 := Subtype.ext (Subgroup.mem_bot.1 hx)
      rw [this, map_one]
    · rw [← hψ]
      exact hνb
  have hνe : ν = D.cl (subgroupIndicator₂ P₁) := by
    rw [hψ, hψ1]
    congr 1
  obtain ⟨l, hl, hlk⟩ := hCR p P₁ P τ bot_le hSt hP hτP hτ₁ χ₁ hχ₁ b₁ hb₁' κ hκ hbk (hνd ▸ hνe)
  have hlb : l * b₁ ∈ D.C P₁ := D.tw P₁ l hl.1 hl.2 b₁ hb₁
  have hlbτ : D.act τ (l * b₁) = l * b₁ := by rw [map_mul, hbk, ← mul_assoc, hlk]
  obtain ⟨b, hb, hbr⟩ := (hC Γ ⊥ A D p P₁ P bot_le hSt).1 _ hlb (inv_gen D (D.inv P₁ _ hlb) hlbτ (hgen τ hτP hτ₁))
  have hbr' : D.cl (subgroupIndicator₂ P₁) * b = l * b₁ := hbr
  have hrl : D.r ⊥ l ∈ D.X ⊥ := ((hB Γ ⊥ A D).2.2.2.2.2.2.2.1 ⊥ P₁ le_rfl bot_le).2.1 l hl
  have hE := e_idem hB D (⊥ : Subgroup Γ)
  have hrk' : D.cl (subgroupIndicator₂ ⊥) * κ * χ₁ = D.act τ χ₁ := hrk
  refine ⟨χ₁ * D.r ⊥ l, x_mul hB D hχ₁ hrl, ?_, b, hb, ?_⟩
  · refine inv_gen D (τ := τ) (P₁ := P₁) ?_ ?_ (hgen τ hτP hτ₁)
    · intro x hx
      show D.act x (χ₁ * (D.cl (subgroupIndicator₂ ⊥) * l)) = χ₁ * (D.cl (subgroupIndicator₂ ⊥) * l)
      rw [map_mul, map_mul, hI₁ x hx, act_e D (normalizes_bot x), D.inv P₁ l hl.1 x hx]
    · show D.act τ (χ₁ * (D.cl (subgroupIndicator₂ ⊥) * l)) = χ₁ * (D.cl (subgroupIndicator₂ ⊥) * l)
      rw [map_mul, map_mul, act_e D (normalizes_bot τ), ← hrk']
      linear_combination (κ * χ₁ * D.act τ l) * hE + (D.cl (subgroupIndicator₂ ⊥) * χ₁) * hlk
  · show D.cl (subgroupIndicator₂ ⊥) * b = χ₁ * (D.cl (subgroupIndicator₂ ⊥) * l) * a
    have h01 : D.cl (subgroupIndicator₂ ⊥) * D.cl (subgroupIndicator₂ P₁) = D.cl (subgroupIndicator₂ ⊥) := by
      rw [← map_mul]
      congr 1
      funext x
      by_cases hx : x = 1
      · subst hx
        simp [subgroupIndicator₂, P₁.one_mem]
      · simp [subgroupIndicator₂, hx]
    have hχe := e_mul D hχ₁
    linear_combination (-b) * h01 + (D.cl (subgroupIndicator₂ ⊥)) * hbr' + l * hrb - (l * a) * hχe

end CyclicDescentStep
open CyclicDescentStep

theorem cRc (hB : Bas) : CRc := by
  intro Γ _ _ N A _ _ D a ha n hd hcop p H₁ H τ hN hS hP hτ hτ₁ χ hχ b hb κ hκ hact hprod
  have : Fact Bas := ⟨hB⟩
  have hnm := normalizes_of_step hS hτ
  have hd' : D.u * b = (n : ℂ) • D.u := by
    have h1 : D.u * D.r N b = D.u * b := by
      show D.u * (D.cl (subgroupIndicator₂ N) * b) = _
      rw [← mul_assoc, D.u_cl]
      simp [subgroupIndicator₂]
    rw [← h1, hb.2, ← mul_assoc, hχ.2]
    exact hd
  obtain ⟨ω, hω, huω, descentField1⟩ := D.cen H₁ b hb.1 n hd'
  have hpn : n.Coprime p := by
    have h1 : p ∣ Fintype.card Γ := by
      rw [← Nat.card_eq_fintype_card, ← hS.2.2.2]
      exact (Subgroup.relIndex_dvd_card H₁ H).trans (Subgroup.card_subgroup_dvd_card H)
    exact Nat.Coprime.coprime_dvd_right h1 hcop
  obtain ⟨μ, hμ, hμe⟩ := cob D hnm hκ ⟨hω, huω⟩ hpn hprod (descentField1 τ (conjSubgroup_eq_of_normalizes hnm) κ hκ.1 hκ.2 hact)
  refine ⟨D.st μ, x_st hB D hμ, ?_⟩
  rw [← D.st_act, hμe, map_mul]
  calc D.st κ * D.st μ * κ = (κ * D.st κ) * D.st μ := by ring
    _ = D.st μ := by rw [mul_st D hκ, e_mul D (x_st hB D hμ)]

theorem st2 (hB : Bas) (hG : CyclicQuotientStepsExist) (hF : Free) (hC : Cyc) (hS : SolvableGaloisCharacter) (hT : Trans) : TwistDescendsToPrimePowerSubgroup := by
  intro Γ _ _ A _ _ D a ha hinv hCR P hPP
  obtain ⟨p, hp, hP⟩ := hPP
  have main : ∀ P : Subgroup Γ, IsPGroup p P → ∃ χ ∈ D.X ⊥, D.Inv P χ ∧ (D.T P (χ * a)).Nonempty := by
    intro P
    induction P using WellFoundedLT.induction with
    | ind P ih =>
      intro hP
      by_cases hb : P = ⊥
      · subst hb
        refine ⟨_, x_one hB D ⊥, ?_, a, ha, rfl⟩
        intro h hh
        rw [Subgroup.mem_bot.1 hh, map_one]
        rfl
      · obtain ⟨P₁, hSt⟩ := (hG Γ).2.1 p P hp hP hb
        obtain ⟨⟨τ, hτP, hτ₁⟩, -⟩ := (hG Γ).2.2.1 p P₁ P hSt
        have hlt : P₁ < P := lt_of_le_of_ne hSt.2.1 (fun h => hτ₁ (h ▸ hτP))
        exact step hB hG hF hC hS hT D ha hinv hCR hp hP hSt (ih P₁ hlt (hP.to_le hSt.2.1))
  exact main P hP
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace ClassFunctionFreeness
variable {Γ : Type} [Group Γ] [Fintype Γ] {N : Subgroup Γ} {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ N A)

theorem extendChar_one (H : Subgroup Γ) : ec H (1 : H →* ℂˣ) = subgroupIndicator₂ H := by
  funext x; by_cases h : x ∈ H <;> simp [ec, e0, subgroupIndicator₂, h]

theorem extendChar_mul (H : Subgroup Γ) (ψ φ : H →* ℂˣ) : ec H (ψ * φ) = ec H ψ * ec H φ := by
  funext x; by_cases h : x ∈ H <;> simp [ec, e0, h]

theorem character_pow_zero {H : Subgroup Γ} (ψ : H →* ℂˣ) : ψ ^ 0 = 1 := by
  ext x; simp

theorem character_pow_apply {H : Subgroup Γ} (ψ : H →* ℂˣ) (j : ℕ) (x : H) : (ψ ^ j) x = ψ x ^ j := by
  simp

theorem character_pow_succ {H : Subgroup Γ} (ψ : H →* ℂˣ) (j : ℕ) : ψ ^ (j + 1) = ψ ^ j * ψ :=
  MonoidHom.ext fun x => by rw [MonoidHom.mul_apply, character_pow_apply, character_pow_apply, pow_succ]

theorem subgroupIndicator_mul_self (H : Subgroup Γ) : subgroupIndicator₂ H * subgroupIndicator₂ H = (subgroupIndicator₂ H : Γ → ℂ) := by
  funext x; by_cases h : x ∈ H <;> simp [subgroupIndicator₂, h]

theorem subgroupIndicator_inv (H : Subgroup Γ) : (fun x => subgroupIndicator₂ H x⁻¹) = (subgroupIndicator₂ H : Γ → ℂ) := by
  funext x; simp [subgroupIndicator₂]

theorem fix_pow {H : Subgroup Γ} {a : A} (ha : a ∈ D.C H) {ψ : H →* ℂˣ}
    (h : D.cl (ec H ψ) * a = a) (j : ℕ) : D.cl (ec H (ψ ^ j)) * a = a := by
  induction j with
  | zero => rw [character_pow_zero, extendChar_one]; exact D.supp H a ha
  | succ j ih => rw [character_pow_succ, extendChar_mul, map_mul, mul_assoc, h, ih]

theorem innerProduct_eq_ite {H : Subgroup Γ} {a b : A} (ha : a ∈ D.C H) (hb : b ∈ D.C H) :
    D.ip H a b = if a = b then 1 else 0 := by
  have h0 : (Nat.card H : ℚ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [Dat.ip, D.orth H a ha b hb]
  split_ifs
  · exact div_self h0
  · simp

theorem innerProduct_self_eq_one {H : Subgroup Γ} {a : A} (ha : a ∈ D.C H) : D.ip H a a = 1 := by
  rw [innerProduct_eq_ite D ha ha, if_pos rfl]

theorem innerProduct_sum_left (H : Subgroup Γ) (s : Finset ℕ) (f : ℕ → A) (b : A) :
    D.ip H (∑ j ∈ s, f j) b = ∑ j ∈ s, D.ip H (f j) b := by
  simp only [Dat.ip, Finset.sum_mul, map_sum, Finset.sum_div]

theorem innerProduct_nsmul_nsmul (H : Subgroup Γ) (k : ℕ) (a : A) :
    D.ip H (k • a) (k • a) = (k * k : ℚ) * D.ip H a a := by
  have e : (k • a) * D.st (k • a) = (k * k) • (a * D.st a) := by
    rw [map_nsmul]; simp only [nsmul_eq_mul]; push_cast; ring
  rw [Dat.ip, e, map_nsmul, nsmul_eq_mul, Dat.ip, mul_div_assoc]
  push_cast; rfl

theorem ipr (hB : Bas) {K H : Subgroup Γ} {c d : A} (hc : D.Inv H c) (hd : D.Inv H d) (m : ℕ)
    (f : ℕ → Γ → ℂ) (hf : inducedFunction H K (subgroupIndicator₂ K) = ∑ j ∈ Finset.range m, f j) :
    D.ip K (D.r K c) (D.r K d) = ∑ j ∈ Finset.range m, D.ip H (D.cl (f j) * c) d := by
  obtain ⟨b1, b2, b3, -⟩ := hB Γ N A D
  have e1 := b2 K (D.r K c) d (subgroupIndicator₂ K)
  rw [subgroupIndicator_inv] at e1
  have e0 : D.cl (subgroupIndicator₂ K) * D.r K c = D.r K c := by
    simp only [Dat.r]; rw [← mul_assoc, ← map_mul, subgroupIndicator_mul_self]
  rw [e0] at e1
  change D.ip K (D.r K c) (D.cl (subgroupIndicator₂ K) * d) = _
  rw [← e1, ← b1 H K (D.r K c) d hd, Dat.r, b3 H K _ c hc, hf, map_sum, Finset.sum_mul, innerProduct_sum_left]

theorem ip_cl_ec_mul_eq_ite (hB : Bas) {H : Subgroup Γ} {c d : A} (hc : c ∈ D.C H) (hd : d ∈ D.C H) (ψ : H →* ℂˣ) :
    D.ip H (D.cl (ec H ψ) * c) d = if D.cl (ec H ψ) * c = d then 1 else 0 := by
  obtain ⟨-, -, -, -, -, -, -, -, b9⟩ := hB Γ N A D
  have h := (b9 H).2.1 ψ
  exact innerProduct_eq_ite D (D.tw H _ h.1 h.2 c hc) hd

theorem i_inv {H₁ H : Subgroup Γ} (hle : H₁ ≤ H) {p : ℕ} (hi : H₁.relIndex H = p) {a : A}
    (ha : D.Inv H a) : D.i H H₁ a = (p : ℂ) • a := by
  have hc : Nat.card H = p * Nat.card H₁ := by
    have h1 := Subgroup.card_mul_index (H₁.subgroupOf H)
    rw [Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv] at h1
    rw [← h1, ← hi, Subgroup.relIndex, mul_comm]
  have h0 : (Nat.card H₁ : ℂ) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have e : ∑ h : H, D.act h a = (Nat.card H : ℂ) • a := by
    have e1 : ∀ h : H, D.act h a = a := fun h => ha h.1 h.2
    simp only [e1]
    simp [Nat.card_eq_fintype_card, Nat.cast_smul_eq_nsmul]
  rw [Dat.i, e, smul_smul, hc]
  push_cast
  congr 1
  field_simp

theorem fix_root {H : Subgroup Γ} {c : A} (hc : c ∈ D.C H) {p : ℕ} (hp : p.Prime) {η : H →* ℂˣ}
    (hηp : η ^ p = 1) {j : ℕ} (h0 : j ≠ 0) (hj : j < p) (h : D.cl (ec H (η ^ j)) * c = c) :
    D.cl (ec H η) * c = c := by
  have hco : Nat.Coprime j p := (Nat.coprime_comm.1 ((Nat.Prime.coprime_iff_not_dvd hp).2
    (fun hd => h0 (Nat.eq_zero_of_dvd_of_lt hd hj))))
  obtain ⟨m, -, hm⟩ := Nat.exists_mul_mod_eq_one_of_coprime hco hp.one_lt
  have e : (η ^ j) ^ m = η := MonoidHom.ext fun x => by
    have h1 : η x ^ p = 1 := by rw [← character_pow_apply, hηp]; rfl
    rw [character_pow_apply, character_pow_apply, ← pow_mul, pow_eq_pow_mod _ h1, hm, pow_one]
  have := fix_pow D hc h m
  rwa [e] at this

theorem desc (hB : Bas) {p : ℕ} {H₁ H : Subgroup Γ} (hp : p.Prime) (hle : H₁ ≤ H)
    (hi : H₁.relIndex H = p) (hN : N ≤ H₁) (η : H →* ℂˣ) (hηp : η ^ p = 1)
    (hind : inducedFunction H H₁ (subgroupIndicator₂ H₁) = ∑ j ∈ Finset.range p, ec H (η ^ j)) {a : A} (ha : a ∈ D.C H₁)
    (hinv : D.Inv H a) : ∃ b ∈ D.C H, D.r H₁ b = a := by
  obtain ⟨-, -, -, -, -, -, b7, b8, -⟩ := hB Γ N A D
  have hcl : D.i H H₁ a ∈ AddSubmonoid.closure (D.C H) := D.ind H₁ H hN hle a ha
  obtain ⟨S, hS, hsum, -⟩ := b7 H _ hcl
  have hia := i_inv D hle hi hinv
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr : D.r H₁ S.sum = p • a := by
    rw [← hsum, hia, Dat.r, mul_smul_comm, D.supp H₁ a ha, Nat.cast_smul_eq_nsmul]
  have hk := (b8 H₁ H hN hle).2.2.2 S hS a ha p hr
  have hane : a ≠ 0 := fun h => by
    have := innerProduct_self_eq_one D ha
    simp [h, Dat.ip] at this
  have hSne : S ≠ 0 := by
    rintro rfl
    rw [hia, Multiset.sum_zero] at hsum
    exact hane ((smul_eq_zero_iff_right hp0).1 hsum)
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hSne
  obtain ⟨k, hk0, hkc⟩ := hk c hc
  have hcC := hS c hc
  have key := ipr D hB (D.inv H c hcC) (D.inv H c hcC) p (fun j => ec H (η ^ j)) hind
  rw [hkc, innerProduct_nsmul_nsmul, innerProduct_self_eq_one D ha, mul_one] at key
  simp only [ip_cl_ec_mul_eq_ite D hB hcC hcC] at key
  refine ⟨c, hcC, ?_⟩
  by_cases hf : D.cl (ec H η) * c = c
  · exfalso
    have h1 : ∀ j ∈ Finset.range p, (if D.cl (ec H (η ^ j)) * c = c then (1 : ℚ) else 0) = 1 :=
      fun j _ => if_pos (fix_pow D hcC hf j)
    rw [Finset.sum_congr rfl h1] at key
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at key
    have h2 : k * k = p := by exact_mod_cast key
    exact Irreducible.not_isSquare hp ⟨k, h2.symm⟩
  · have h1 : ∑ j ∈ Finset.range p, (if D.cl (ec H (η ^ j)) * c = c then (1 : ℚ) else 0) = 1 := by
      rw [Finset.sum_eq_single 0]
      · rw [character_pow_zero, extendChar_one, if_pos (D.supp H c hcC)]
      · intro j hj h0
        exact if_neg fun h => hf (fix_root D hcC hp hηp h0 (Finset.mem_range.1 hj) h)
      · intro h; exact absurd (Finset.mem_range.2 hp.pos) h
    rw [h1] at key
    have h2 : k * k = 1 := by exact_mod_cast key
    have h3 : k = 1 := Nat.eq_one_of_mul_eq_one_right h2
    rw [hkc, h3, one_smul]

end ClassFunctionFreeness

theorem free (hB : Bas) (hG : CyclicQuotientStepsExist) : Free := by
  intro Γ _ _ N A _ _ D H hN a ha hr ψ h1 hfix
  have hNK : N ≤ ψ.ker.map H.subtype := fun x hx =>
    ⟨⟨x, hN hx⟩, MonoidHom.mem_ker.2 (h1 ⟨x, hN hx⟩ hx), rfl⟩
  have hKH : ψ.ker.map H.subtype ≤ H := Subgroup.map_subtype_le _
  obtain ⟨-, -, -, -, -, -, -, b8, -⟩ := hB Γ N A D
  have hrK := (b8 _ H hNK hKH).1 a ha hr
  have e := ClassFunctionFreeness.ipr D hB (D.inv H a ha) (D.inv H a ha) (orderOf ψ) (fun j => ec H (ψ ^ j))
    ((hG Γ).2.2.2.1 H ψ)
  have h2 : ∀ j ∈ Finset.range (orderOf ψ), D.ip H (D.cl (ec H (ψ ^ j)) * a) a = 1 := fun j _ => by
    rw [ClassFunctionFreeness.fix_pow D ha hfix j, ClassFunctionFreeness.innerProduct_self_eq_one D ha]
  rw [ClassFunctionFreeness.innerProduct_self_eq_one D hrK, Finset.sum_congr rfl h2] at e
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one] at e
  have h3 : orderOf ψ = 1 := by exact_mod_cast e.symm
  exact orderOf_eq_one_iff.1 h3

theorem cyc (hB : Bas) (hG : CyclicQuotientStepsExist) : Cyc := by
  intro Γ _ _ N A _ _ D p H₁ H hN hS
  obtain ⟨-, -, -, ⟨η, hη1, hηp, hind, -⟩, -⟩ := (hG Γ).2.2.1 p H₁ H hS
  refine ⟨fun a ha hinv => ClassFunctionFreeness.desc D hB hS.1 hS.2.1 hS.2.2.2 hN η hηp hind ha hinv, ?_⟩
  intro b hb b' hb' hrb hrr
  have key := ClassFunctionFreeness.ipr D hB (D.inv H b hb) (D.inv H b' hb') p (fun j => ec H (η ^ j)) hind
  rw [← hrr, ClassFunctionFreeness.innerProduct_self_eq_one D hrb] at key
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero (key ▸ one_ne_zero : _ ≠ (0 : ℚ))
  have he : D.cl (ec H (η ^ j)) * b = b' := by
    by_contra h
    exact hj (by rw [ClassFunctionFreeness.ip_cl_ec_mul_eq_ite D hB hb hb', if_neg h])
  refine ⟨η ^ j, fun x hx => ?_, he.symm⟩
  have := (hη1 x).2 hx
  simp [this]

end NonSolubleDescent
end
end
section
open scoped Classical
open Module
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace RepresentationTraceTensor
theorem tr_add {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] (p : Submodule ℂ V)
    (f : V →ₗ[ℂ] V) (h : ∀ v ∈ p, f v ∈ p) :
    LinearMap.trace ℂ V f = LinearMap.trace ℂ p (f.restrict h) + LinearMap.trace ℂ (V ⧸ p) (p.mapQ p f h) := by
  obtain ⟨q, hq⟩ := Submodule.exists_isCompl p
  let a := p.projectionOnto q hq
  let b := q.projectionOnto p hq.symm
  have e1 : f = (f ∘ₗ p.subtype) ∘ₗ a + (f ∘ₗ q.subtype) ∘ₗ b := LinearMap.ext fun x => by
    simp only [LinearMap.add_apply, LinearMap.comp_apply, Submodule.subtype_apply]
    rw [← map_add]
    exact congrArg f (Submodule.projection_add_projection_eq_self hq x).symm
  have e2 : a ∘ₗ (f ∘ₗ p.subtype) = f.restrict h := LinearMap.ext fun x => by
    simp only [LinearMap.comp_apply, Submodule.subtype_apply]
    exact Submodule.projectionOnto_apply_left hq ⟨f x, h x x.2⟩
  let e := Submodule.quotientEquivOfIsCompl p q hq
  have e3 : b ∘ₗ (f ∘ₗ q.subtype) = e.conj (p.mapQ p f h) := LinearMap.ext fun x => by
    have s : e.symm x = p.mkQ x := by
      rw [LinearEquiv.symm_apply_eq]
      exact (Submodule.quotientEquivOfIsCompl_apply_mk_right hq x).symm
    simp only [LinearEquiv.conj_apply_apply, s, LinearMap.comp_apply, Submodule.subtype_apply]
    exact (Submodule.quotientEquivOfIsCompl_apply_mk hq (f x)).symm
  conv_lhs => rw [e1, map_add, LinearMap.trace_comp_comm' a, LinearMap.trace_comp_comm' b, e2, e3, LinearMap.trace_conj']
section rep
variable {G : Type} [Group G] {V : Type} [AddCommGroup V] [Module ℂ V]
def restrictToInvariantSubmodule (ρ : G →* Module.End ℂ V) (W : Submodule ℂ V) (h : ∀ g, ∀ v ∈ W, ρ g v ∈ W) : G →* Module.End ℂ W where
  toFun g := (ρ g).restrict (h g)
  map_one' := by ext; simp
  map_mul' a b := by ext x; simp
def quotientByInvariantSubmodule (ρ : G →* Module.End ℂ V) (W : Submodule ℂ V) (h : ∀ g, ∀ v ∈ W, ρ g v ∈ W) : G →* Module.End ℂ (V ⧸ W) where
  toFun g := W.mapQ W (ρ g) (h g)
  map_one' := by ext; simp
  map_mul' a b := by ext x; simp
variable [FiniteDimensional ℂ V]
def matrixRepOfFinBasis (ρ : G →* Module.End ℂ V) : G →* Mat (finrank ℂ V) where
  toFun g := LinearMap.toMatrix (finBasis ℂ V) (finBasis ℂ V) (ρ g)
  map_one' := by simp [LinearMap.toMatrix_one]
  map_mul' a b := by rw [map_mul, LinearMap.toMatrix_mul]
theorem matrixRepOfFinBasis_mulVec (ρ : G →* Module.End ℂ V) (g : G) (v : V) :
    Matrix.mulVec (matrixRepOfFinBasis ρ g) ((finBasis ℂ V).equivFun v) = (finBasis ℂ V).equivFun (ρ g v) :=
  LinearMap.toMatrix_mulVec_repr _ _ (ρ g) v
theorem irreducible_matrixRepOfFinBasis (ρ : G →* Module.End ℂ V) (h0 : 0 < finrank ℂ V)
    (hi : ∀ W : Submodule ℂ V, (∀ g, ∀ v ∈ W, ρ g v ∈ W) → W = ⊥ ∨ W = ⊤) : Irr (matrixRepOfFinBasis ρ) := by
  refine ⟨h0, fun U hU => ?_⟩
  let e := (finBasis ℂ V).equivFun
  rcases hi (U.comap (e : V →ₗ[ℂ] _)) (fun g v hv => by
    have := hU g _ hv
    simp only [Submodule.mem_comap, LinearEquiv.coe_coe] at this ⊢
    change e (ρ g v) ∈ U
    rw [← matrixRepOfFinBasis_mulVec]; exact this) with w | w
  · left
    refine (Submodule.eq_bot_iff _).2 fun u hu => ?_
    have : e.symm u ∈ U.comap (e : V →ₗ[ℂ] _) := by simpa using hu
    rw [w, Submodule.mem_bot] at this
    simpa using this
  · right
    refine (Submodule.eq_top_iff').2 fun u => ?_
    have : e.symm u ∈ U.comap (e : V →ₗ[ℂ] _) := by rw [w]; trivial
    simpa using this
def Good (ρ : G →* Module.End ℂ V) (l : List (Σ n : ℕ, G →* Mat n)) : Prop :=
  (∀ p ∈ l, Irr p.2) ∧ (∀ g, LinearMap.trace ℂ V (ρ g) = (l.map fun p => (p.2 g).trace).sum) ∧
    ∀ p ∈ l, ∀ g (c : ℂ), ρ g = c • (1 : Module.End ℂ V) → p.2 g = c • (1 : Mat p.1)
end rep
theorem decomp {G : Type} [Group G] (d : ℕ) : ∀ (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V],
    finrank ℂ V = d → ∀ ρ : G →* Module.End ℂ V, ∃ l, Good ρ l := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro V _ _ _ hd ρ
  by_cases hz : finrank ℂ V = 0
  · have : Subsingleton V := finrank_zero_iff.1 hz
    refine ⟨[], by simp, fun g => ?_, by simp⟩
    rw [Subsingleton.elim (ρ g) 0]; simp
  by_cases hW : ∃ W : Submodule ℂ V, W ≠ ⊥ ∧ W ≠ ⊤ ∧ ∀ g, ∀ v ∈ W, ρ g v ∈ W
  · obtain ⟨W, w0, w1, h⟩ := hW
    have r1 : finrank ℂ W < d := hd ▸ Submodule.finrank_lt w1
    have r0 : finrank ℂ W ≠ 0 := fun e => w0 (Submodule.finrank_eq_zero.1 e)
    have r2 : finrank ℂ (V ⧸ W) < d := by
      have := W.finrank_quotient_add_finrank
      omega
    obtain ⟨l1, a1, b1, c1⟩ := ih _ r1 W rfl (restrictToInvariantSubmodule ρ W h)
    obtain ⟨l2, a2, b2, c2⟩ := ih _ r2 (V ⧸ W) rfl (quotientByInvariantSubmodule ρ W h)
    refine ⟨l1 ++ l2, fun p hp => ?_, fun g => ?_, fun p hp g c e => ?_⟩
    · rcases List.mem_append.1 hp with m | m
      exacts [a1 p m, a2 p m]
    · rw [List.map_append, List.sum_append, ← b1, ← b2]
      exact tr_add W (ρ g) (h g)
    · rcases List.mem_append.1 hp with m | m
      · refine c1 p m g c ?_
        ext x
        simp [restrictToInvariantSubmodule, e]
      · refine c2 p m g c ?_
        ext x
        simp [quotientByInvariantSubmodule, e]
  · refine ⟨[⟨_, matrixRepOfFinBasis ρ⟩], ?_, fun g => ?_, ?_⟩
    · simp only [List.mem_singleton]
      rintro p rfl
      refine irreducible_matrixRepOfFinBasis ρ (Nat.pos_of_ne_zero hz) fun W hh => ?_
      by_contra c
      exact hW ⟨W, fun e => c (Or.inl e), fun e => c (Or.inr e), hh⟩
    · simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero]
      exact LinearMap.trace_eq_matrix_trace ℂ (finBasis ℂ V) (ρ g)
    · simp only [List.mem_singleton]
      rintro p rfl g c e
      change LinearMap.toMatrix _ _ (ρ g) = _
      rw [e, map_smul, LinearMap.toMatrix_one]
end RepresentationTraceTensor
end NonSolubleDescent
end
end
section
open scoped Classical
open Module
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace RepresentationTraceTensor
section ind
variable {G N : Type} [Group G] [Group N] [Fintype G] [Fintype N] (ι : N →* G) (χ : N →* ℂˣ)
def RightEquivariantFunctions : Submodule ℂ (G → ℂ) where
  carrier := {F | ∀ x n, F (x * ι n) = (χ n⁻¹ : ℂ) * F x}
  add_mem' {a b} ha hb x n := by simp only [Pi.add_apply, ha x n, hb x n, mul_add]
  zero_mem' x n := by simp
  smul_mem' c a ha x n := by
    simp only [Pi.smul_apply, ha x n, smul_eq_mul]; ring
def LeftTranslationRepresentation : G →* Module.End ℂ (G → ℂ) where
  toFun g := { toFun := fun F x => F (g⁻¹ * x), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  map_one' := by ext F x; simp
  map_mul' a b := by ext F x; simp [mul_assoc]
def EquivariantFunctionProjector : (G → ℂ) →ₗ[ℂ] (G → ℂ) where
  toFun F x := (Fintype.card N : ℂ)⁻¹ * ∑ n, (χ n : ℂ) * F (x * ι n)
  map_add' a b := by
    funext x
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c a := by
    funext x
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
theorem leftTranslate_apply (g : G) (F : G → ℂ) (x : G) : LeftTranslationRepresentation g F x = F (g⁻¹ * x) := rfl
theorem characterProjection_apply (F : G → ℂ) (x : G) :
    EquivariantFunctionProjector ι χ F x = (Fintype.card N : ℂ)⁻¹ * ∑ n, (χ n : ℂ) * F (x * ι n) := rfl
theorem characterProjection_mem (F : G → ℂ) : EquivariantFunctionProjector ι χ F ∈ RightEquivariantFunctions ι χ := fun x m => by
  have key : ∑ n, (χ n : ℂ) * F (x * ι m * ι n) = (χ m⁻¹ : ℂ) * ∑ n, (χ n : ℂ) * F (x * ι n) := by
    rw [Finset.mul_sum]
    refine Fintype.sum_equiv (Equiv.mulLeft m) _ _ fun n => ?_
    have u : (χ n : ℂ) = (χ m⁻¹ : ℂ) * (χ (m * n) : ℂ) := by
      rw [← Units.val_mul, ← map_mul]; simp
    have v : x * ι m * ι n = x * ι (m * n) := by rw [map_mul, mul_assoc]
    simp only [Equiv.coe_mulLeft]
    rw [v, u, mul_assoc]
  simp only [characterProjection_apply]
  rw [key]; ring
theorem Pj_eq_self_of_mem_Wc {F : G → ℂ} (h : F ∈ RightEquivariantFunctions ι χ) : EquivariantFunctionProjector ι χ F = F := by
  funext x
  have : ∀ n : N, (χ n : ℂ) * F (x * ι n) = F x := fun n => by
    rw [h x n, ← mul_assoc, ← Units.val_mul, ← map_mul]; simp
  simp only [characterProjection_apply, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have : (Fintype.card N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  field_simp
theorem leftTranslate_mem (g : G) (F : G → ℂ) (h : F ∈ RightEquivariantFunctions ι χ) : LeftTranslationRepresentation g F ∈ RightEquivariantFunctions ι χ := fun x n => by
  simp only [leftTranslate_apply]
  rw [← mul_assoc]; exact h _ n
def ρW : G →* Module.End ℂ (RightEquivariantFunctions ι χ) := restrictToInvariantSubmodule LeftTranslationRepresentation (RightEquivariantFunctions ι χ) fun g v hv => leftTranslate_mem ι χ g v hv
theorem ρW_apply (g : G) (F : RightEquivariantFunctions ι χ) : (ρW ι χ g F : G → ℂ) = LeftTranslationRepresentation g F := rfl
theorem tr_ρW (g : G) : LinearMap.trace ℂ (RightEquivariantFunctions ι χ) (ρW ι χ g) = LinearMap.trace ℂ (G → ℂ) (LeftTranslationRepresentation g ∘ₗ EquivariantFunctionProjector ι χ) := by
  have m : ∀ v, (LeftTranslationRepresentation g ∘ₗ EquivariantFunctionProjector ι χ) v ∈ RightEquivariantFunctions ι χ := fun v => leftTranslate_mem ι χ g _ (characterProjection_mem ι χ v)
  rw [tr_add (RightEquivariantFunctions ι χ) (LeftTranslationRepresentation g ∘ₗ EquivariantFunctionProjector ι χ) fun v _ => m v]
  have e1 : (LeftTranslationRepresentation g ∘ₗ EquivariantFunctionProjector ι χ).restrict (fun v _ => m v) = ρW ι χ g := by
    ext1 F
    refine Subtype.ext ?_
    rw [ρW_apply, LinearMap.coe_restrict_apply, LinearMap.comp_apply, Pj_eq_self_of_mem_Wc ι χ F.2]
  have e2 : (RightEquivariantFunctions ι χ).mapQ (RightEquivariantFunctions ι χ) (LeftTranslationRepresentation g ∘ₗ EquivariantFunctionProjector ι χ) (fun v _ => m v) = 0 := by
    refine Submodule.linearMap_qext _ (LinearMap.ext fun v => ?_)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mapQ_apply, LinearMap.zero_apply]
    exact (Submodule.Quotient.mk_eq_zero _).2 (m v)
  rw [e1, e2, map_zero, add_zero]
theorem trace_leftTranslate_comp_characterProjection (g : G) : LinearMap.trace ℂ (G → ℂ) (LeftTranslationRepresentation g ∘ₗ EquivariantFunctionProjector ι χ) =
    (Fintype.card N : ℂ)⁻¹ * ∑ x, ∑ n, if ι n = x⁻¹ * g * x then (χ n : ℂ) else 0 := by
  rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ G), LinearMap.toMatrix_eq_toMatrix', Matrix.trace, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp only [Matrix.diag, LinearMap.toMatrix'_apply, LinearMap.comp_apply, leftTranslate_apply, characterProjection_apply]
  congr 1
  refine Finset.sum_congr rfl fun n _ => ?_
  have : g⁻¹ * x * ι n = x ↔ ι n = x⁻¹ * g * x := by
    constructor
    · intro e
      calc ι n = (g⁻¹ * x)⁻¹ * (g⁻¹ * x * ι n) := by group
        _ = x⁻¹ * g * x := by rw [e]; group
    · intro e
      rw [e]; group
  rw [Pi.single_apply]
  simp only [this, mul_ite, mul_one, mul_zero]
theorem ρW_sc (hn : ∀ (x : G) (n : N), ∃ m, ι m = x * ι n * x⁻¹)
    (hi : ∀ (g : G) (x y : N), ι y = g * ι x * g⁻¹ → χ y = χ x) (n : N) :
    ρW ι χ (ι n) = (χ n : ℂ) • (1 : Module.End ℂ (RightEquivariantFunctions ι χ)) := by
  ext1 F
  refine Subtype.ext (funext fun x => ?_)
  obtain ⟨m, hm⟩ := hn x⁻¹ n⁻¹
  have e1 : (ι n)⁻¹ * x = x * ι m := by rw [hm, map_inv]; group
  have e2 : χ m⁻¹ = χ n := by
    rw [map_inv, hi x⁻¹ n⁻¹ m hm, map_inv, inv_inv]
  rw [ρW_apply, leftTranslate_apply, e1, F.2 x m, e2]
  simp
end ind
end RepresentationTraceTensor
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace RepresentationTraceTensor
variable {Γ : Type} [Group Γ] [Fintype Γ]
theorem sum_ite_inclusion_eq_extendChar {N G : Subgroup Γ} (hNG : N ≤ G) (χ : N →* ℂˣ) (y : G) :
    ∑ n : N, (if Subgroup.inclusion hNG n = y then (χ n : ℂ) else 0) = ec N χ (y : Γ) := by
  by_cases hy : (y : Γ) ∈ N
  · have e : ∀ n : N, Subgroup.inclusion hNG n = y ↔ n = ⟨y, hy⟩ := fun n => by
      constructor
      · intro e; exact Subtype.ext (congrArg (fun z : G => (z : Γ)) e)
      · intro e; subst e; exact Subtype.ext rfl
    simp only [e, Finset.sum_ite_eq', Finset.mem_univ, if_true]
    exact (e0_val N (fun x => (χ x : ℂ)) ⟨y, hy⟩).symm
  · have e : ∀ n : N, Subgroup.inclusion hNG n ≠ y := fun n h => hy (by
      have := congrArg Subtype.val h
      simp only [Subgroup.coe_inclusion] at this
      exact this ▸ n.2)
    simp only [e, if_false, Finset.sum_const_zero]
    exact (e0_not N _ hy).symm
theorem induced_extendChar_eq_sum_irreducible_trace {N G : Subgroup Γ} (hN : N.Normal) (hNG : N ≤ G) (χ : N →* ℂˣ)
    (hi : ∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x) :
    ∃ (I : Type) (_ : Fintype I) (n : I → ℕ) (θ : ∀ i, G →* Mat (n i)), (∀ i, Irr (θ i) ∧ IsScalarCharacterOn (θ i) χ) ∧
      inducedFunction G N (ec N χ) = ∑ i, trF G (θ i) := by
  let ι : N →* G := Subgroup.inclusion hNG
  have hn : ∀ (x : G) (n : N), ∃ m, ι m = x * ι n * x⁻¹ := fun x n =>
    ⟨⟨x * n * (x : Γ)⁻¹, hN.conj_mem n n.2 x⟩, Subtype.ext rfl⟩
  have hi' : ∀ (g : G) (x y : N), ι y = g * ι x * g⁻¹ → χ y = χ x := fun g x y e =>
    hi g g.2 x y (congrArg Subtype.val e)
  obtain ⟨l, a, b, c⟩ := decomp _ (RightEquivariantFunctions ι χ) rfl (ρW ι χ)
  refine ⟨Fin l.length, inferInstance, fun i => (l[i.1]).1, fun i => (l[i.1]).2,
    fun i => ⟨a _ (List.getElem_mem _), fun x y e => ?_⟩, ?_⟩
  · have : y = ι x := Subtype.ext e
    subst this
    exact c _ (List.getElem_mem _) (ι x) (χ x) (ρW_sc ι χ hn hi' x)
  · funext x
    rw [Finset.sum_apply]
    by_cases h : x ∈ G
    · lift x to G using h
      simp only [trF, e0_val]
      rw [Fin.sum_univ_fun_getElem l (fun p => (p.2 x).trace), ← b, tr_ρW, trace_leftTranslate_comp_characterProjection,
        ← Nat.card_eq_fintype_card]
      simp only [inducedFunction]
      congr 1
      refine Finset.sum_congr rfl fun h _ => ?_
      convert (sum_ite_inclusion_eq_extendChar hNG χ (h⁻¹ * x * h)).symm
      all_goals rfl
    · have : ∀ h : G, ec N χ ((h : Γ)⁻¹ * x * h) = 0 := fun h => dif_neg fun m => by
        have := hNG m
        exact ‹x ∉ G› (by
          have e : x = h * ((h : Γ)⁻¹ * x * h) * (h : Γ)⁻¹ := by group
          rw [e]
          exact G.mul_mem (G.mul_mem h.2 this) (G.inv_mem h.2))
      simp [inducedFunction, this, trF, e0, h]
end RepresentationTraceTensor
theorem rp : CharacterTheoryFacts := by
  intro Γ _ _ G
  exact ⟨fun n n' θ θ' h h' => RepresentationTraceTensor.extendedTrace_orthogonality G θ θ' h h', fun N hN hNG χ =>
    ⟨fun n n' θ θ' s s' => RepresentationTraceTensor.exists_tensor_dual_trivial_scalarCharacter χ θ θ' s s', fun hi => RepresentationTraceTensor.induced_extendChar_eq_sum_irreducible_trace hN hNG χ hi⟩⟩
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace TwistTransitivity
variable {Γ : Type} [Group Γ]

lemma subgroupIndicator_idem (H : Subgroup Γ) : subgroupIndicator₂ H * subgroupIndicator₂ H = subgroupIndicator₂ H := by
  funext x; by_cases hx : x ∈ H <;> simp [subgroupIndicator₂, hx]

lemma subgroupIndicator_mul_of_le {H' H : Subgroup Γ} (h : H' ≤ H) : subgroupIndicator₂ H' * subgroupIndicator₂ H = subgroupIndicator₂ H' := by
  funext x
  by_cases hx : x ∈ H'
  · simp [subgroupIndicator₂, hx, h hx]
  · simp [subgroupIndicator₂, hx]

lemma extendChar_one_eq_indicator (H : Subgroup Γ) : ec H 1 = subgroupIndicator₂ H := by
  funext x; by_cases hx : x ∈ H <;> simp [ec, e0, subgroupIndicator₂, hx]

lemma extendChar_mul_extendChar (H : Subgroup Γ) (ψ ψ' : H →* ℂˣ) : ec H ψ * ec H ψ' = ec H (ψ * ψ') := by
  funext x; by_cases hx : x ∈ H <;> simp [ec, e0, hx]

lemma ec_apply_coe (H : Subgroup Γ) (ψ : H →* ℂˣ) (x : H) : ec H ψ (x : Γ) = (ψ x : ℂ) := by
  simp [ec, e0]

lemma indicator_mul_extendChar_of_restrict {H₁ H : Subgroup Γ} (hle : H₁ ≤ H) (ψ₁ : H₁ →* ℂˣ) (ψ : H →* ℂˣ)
    (h : ∀ (x : H₁) (y : H), (y : Γ) = x → ψ y = ψ₁ x) : subgroupIndicator₂ H₁ * ec H ψ = ec H₁ ψ₁ := by
  funext x
  by_cases hx : x ∈ H₁
  · have := h ⟨x, hx⟩ ⟨x, hle hx⟩ rfl
    simp [subgroupIndicator₂, ec, e0, hx, hle hx, this]
  · simp [subgroupIndicator₂, ec, e0, hx]

lemma indicator_bot_mul_extendChar (H : Subgroup Γ) (ψ : H →* ℂˣ) : subgroupIndicator₂ ⊥ * ec H ψ = subgroupIndicator₂ (⊥ : Subgroup Γ) := by
  rw [indicator_mul_extendChar_of_restrict bot_le (1 : (⊥ : Subgroup Γ) →* ℂˣ) ψ, extendChar_one_eq_indicator]
  intro x y h
  have : y = 1 := Subtype.ext (by rw [h]; exact Subgroup.mem_bot.1 x.2)
  rw [this]; simp

lemma conj_iff {H₁ H : Subgroup Γ} (hn : ∀ h ∈ H, ∀ x ∈ H₁, h * x * h⁻¹ ∈ H₁) {τ : Γ} (hτ : τ ∈ H) (x : Γ) :
    τ⁻¹ * x * τ ∈ H₁ ↔ x ∈ H₁ := by
  constructor
  · intro h
    have := hn τ hτ _ h
    have e : τ * (τ⁻¹ * x * τ) * τ⁻¹ = x := by group
    rwa [e] at this
  · intro h
    have := hn τ⁻¹ (H.inv_mem hτ) _ h
    rwa [inv_inv] at this

lemma conj_bot (g x : Γ) : g⁻¹ * x * g ∈ (⊥ : Subgroup Γ) ↔ x ∈ (⊥ : Subgroup Γ) :=
  conj_iff (H := ⊤) (fun h _ x hx => by
    rw [Subgroup.mem_bot] at hx ⊢; simp [hx]) (Subgroup.mem_top g) x

lemma conjSubgroup_eq_of_conj_mem {H₁ H : Subgroup Γ} (hn : ∀ h ∈ H, ∀ x ∈ H₁, h * x * h⁻¹ ∈ H₁) {τ : Γ} (hτ : τ ∈ H) :
    cj τ H₁ = H₁ := by
  ext x
  simp only [cj, Subgroup.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact hn τ hτ y hy
  · intro hx
    exact ⟨τ⁻¹ * x * τ, (conj_iff hn hτ x).2 hx, by simp [MulAut.conj_apply]; group⟩

lemma solv {H₁ H : Subgroup Γ} (hle : H₁ ≤ H) (hs : Group.IsSolvable H) : Group.IsSolvable H₁ :=
  Group.isSolvable_of_isSolvable_injective (Subgroup.inclusion_injective hle)

variable [Fintype Γ]

lemma card_lt {p : ℕ} {H₁ H : Subgroup Γ} (h : Step p H₁ H) : Nat.card H₁ < Nat.card H := by
  obtain ⟨hp, hle, -, hi⟩ := h
  have e : Nat.card (H₁.subgroupOf H) = Nat.card H₁ := Nat.card_congr (Subgroup.subgroupOfEquivOfLe hle).toEquiv
  have m := Subgroup.card_mul_index (H₁.subgroupOf H)
  rw [e] at m
  have i : (H₁.subgroupOf H).index = p := hi
  rw [i] at m
  have pos : 0 < Nat.card H₁ := Nat.card_pos
  have := hp.two_le
  nlinarith

variable {A : Type} [CommRing A] [Algebra ℂ A] (D : Dat Γ ⊥ A)

lemma cl_indicator_mul_of_le {H' H : Subgroup Γ} (h : H' ≤ H) : D.cl (subgroupIndicator₂ H') * D.cl (subgroupIndicator₂ H) = D.cl (subgroupIndicator₂ H') := by
  rw [← map_mul, subgroupIndicator_mul_of_le h]

lemma r_r {H' H : Subgroup Γ} (h : H' ≤ H) (a : A) : D.r H' (D.r H a) = D.r H' a := by
  unfold Dat.r; rw [← mul_assoc, cl_indicator_mul_of_le D h]

lemma act_ind {H₁ : Subgroup Γ} {τ : Γ} (h : ∀ x, τ⁻¹ * x * τ ∈ H₁ ↔ x ∈ H₁) :
    D.act τ (D.cl (subgroupIndicator₂ H₁)) = D.cl (subgroupIndicator₂ H₁) := by
  rw [D.act_cl]; congr 1; funext x; simp [subgroupIndicator₂, h]

lemma act_r {H₁ : Subgroup Γ} {τ : Γ} (h : ∀ x, τ⁻¹ * x * τ ∈ H₁ ↔ x ∈ H₁) (a : A) :
    D.act τ (D.r H₁ a) = D.r H₁ (D.act τ a) := by
  unfold Dat.r; rw [map_mul, act_ind D h]

theorem galois_exists_eq_cl_extendChar_of_isSolvable (hB : Bas) (hG : CyclicQuotientStepsExist) (hC : Cyc) (D : Dat Γ ⊥ A) (n : ℕ) : ∀ H : Subgroup Γ, Nat.card H = n →
    Group.IsSolvable H → ∀ c ∈ D.X H, D.r ⊥ c = D.cl (subgroupIndicator₂ ⊥) → ∃ ψ : H →* ℂˣ, c = D.cl (ec H ψ) := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn hs c hc hr
  by_cases hb : H = ⊥
  · subst hb
    refine ⟨1, ?_⟩
    rw [extendChar_one_eq_indicator, ← hr]
    exact (D.supp ⊥ c hc.1).symm
  obtain ⟨p, H₁, hst⟩ := (hG Γ).1 H hs hb
  have hle := hst.2.1
  have hnorm := hst.2.2.1
  have hsub := (hB Γ ⊥ A D).2.2.2.2.2.2.2.1 H₁ H bot_le hle
  have c9 := (hB Γ ⊥ A D).2.2.2.2.2.2.2.2 H
  have hc1 : D.r H₁ c ∈ D.X H₁ := hsub.2.1 c hc
  obtain ⟨ψ₁, h1⟩ := ih _ (hn ▸ card_lt hst) H₁ rfl (solv hle hs) _ hc1 (by rw [r_r D bot_le]; exact hr)
  have hinv : ∀ h ∈ H, ∀ x y : H₁, (y : Γ) = h * x * h⁻¹ → ψ₁ y = ψ₁ x := by
    intro h hh x y hxy
    have t : D.act h (D.r H₁ c) = D.r H₁ c := by
      rw [act_r D (conj_iff hnorm hh), D.inv H c hc.1 h hh]
    rw [h1, D.act_cl] at t
    have t2 := congr_fun (D.cl_inj t) (y : Γ)
    have e : h⁻¹ * (y : Γ) * h = x := by rw [hxy]; group
    simp only [e, ec_apply_coe] at t2
    exact Units.ext t2.symm
  obtain ⟨ψ', hψ'⟩ := ((hG Γ).2.2.1 p H₁ H hst).2.2.2.2 ψ₁ hinv
  have hr' : D.r H₁ (D.cl (ec H ψ')) = D.r H₁ c := by
    rw [h1]; unfold Dat.r; rw [← map_mul, indicator_mul_extendChar_of_restrict hle ψ₁ ψ' hψ']
  obtain ⟨ψ, -, hψ⟩ := ((hC Γ ⊥ A D) p H₁ H bot_le hst).2 (D.cl (ec H ψ')) (c9.2.1 ψ').1 c hc.1
    (by rw [hr']; exact hc1.1) hr'
  exact ⟨ψ * ψ', by rw [hψ, ← map_mul, extendChar_mul_extendChar]⟩

end TwistTransitivity
end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
noncomputable section
namespace NonSolubleDescent
namespace TwistTransitivity
variable {Γ : Type} [Group Γ] [Fintype Γ] {A : Type} [CommRing A] [Algebra ℂ A]

theorem trans_base (hB : Bas) (D : Dat Γ ⊥ A) (a : A) (ha : a ∈ D.C ⊥) (χ χ' : A) (hχ : χ ∈ D.X ⊥) (hχ' : χ' ∈ D.X ⊥)
    (b b' : A) (hb : b ∈ D.T ⊥ (χ * a)) (hb' : b' ∈ D.T ⊥ (χ' * a)) :
    ∃ z ∈ D.X ⊥, b = z * b' ∧ D.r ⊥ z * χ' = χ := by
  have c9 := (hB Γ ⊥ A D).2.2.2.2.2.2.2.2 ⊥
  have e1 : D.cl (subgroupIndicator₂ ⊥) * b = χ * a := hb.2
  have e2 : D.cl (subgroupIndicator₂ ⊥) * b' = χ' * a := hb'.2
  have s1 := D.supp ⊥ b hb.1
  have s2 := D.supp ⊥ b' hb'.1
  have s3 := D.supp ⊥ a ha
  have s4 := D.supp ⊥ χ hχ.1
  have hc := (D.chr ⊥ χ' hχ'.1 hχ'.2).2
  have hzX : χ * D.st χ' ∈ D.X ⊥ := ((c9.2.2.1 χ hχ).2 _ (c9.2.2.1 χ' hχ').1)
  have s5 := D.supp ⊥ _ hzX.1
  refine ⟨χ * D.st χ', hzX, ?_, ?_⟩
  · have b1 : b = χ * a := s1.symm.trans e1
    have b2 : b' = χ' * a := s2.symm.trans e2
    rw [b1, b2]
    linear_combination (-(χ * a)) * hc - χ * s3
  · have : D.r ⊥ (χ * D.st χ') = χ * D.st χ' := s5
    rw [this]
    linear_combination χ * hc + s4

theorem trans_aux (hB : Bas) (hG : CyclicQuotientStepsExist) (hF : Free) (hC : Cyc) (D : Dat Γ ⊥ A) (n : ℕ) : ∀ H : Subgroup Γ,
    Nat.card H = n → Group.IsSolvable H → ∀ a ∈ D.C ⊥, ∀ χ ∈ D.X ⊥, ∀ χ' ∈ D.X ⊥, D.Inv H χ → D.Inv H χ' →
    ∀ b ∈ D.T H (χ * a), ∀ b' ∈ D.T H (χ' * a), ∃ z ∈ D.X H, b = z * b' ∧ D.r ⊥ z * χ' = χ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro H hn hs a ha χ hχ χ' hχ' hIχ hIχ' b hb b' hb'
  by_cases hbot : H = ⊥
  · subst hbot
    exact trans_base hB D a ha χ χ' hχ hχ' b b' hb hb'
  obtain ⟨p, H₁, hst⟩ := (hG Γ).1 H hs hbot
  have hle := hst.2.1
  have hnorm := hst.2.2.1
  have hsub := (hB Γ ⊥ A D).2.2.2.2.2.2.2.1 H₁ H bot_le hle
  have c9 := (hB Γ ⊥ A D).2.2.2.2.2.2.2.2 H
  have d9 := (hB Γ ⊥ A D).2.2.2.2.2.2.2.2 H₁
  have ca : χ * a ∈ D.C ⊥ := D.tw ⊥ χ hχ.1 hχ.2 a ha
  have ca' : χ' * a ∈ D.C ⊥ := D.tw ⊥ χ' hχ'.1 hχ'.2 a ha
  have hb1 : D.r H₁ b ∈ D.T H₁ (χ * a) :=
    ⟨hsub.1 b hb.1 (by rw [hb.2]; exact ca), (r_r D bot_le b).trans hb.2⟩
  have hb1' : D.r H₁ b' ∈ D.T H₁ (χ' * a) :=
    ⟨hsub.1 b' hb'.1 (by rw [hb'.2]; exact ca'), (r_r D bot_le b').trans hb'.2⟩
  obtain ⟨z₁, hz₁, f1, f2⟩ := ih _ (hn ▸ card_lt hst) H₁ rfl (solv hle hs) a ha χ hχ χ' hχ'
    (fun h hh => hIχ h (hle hh)) (fun h hh => hIχ' h (hle hh)) _ hb1 _ hb1'
  have hee : D.cl (subgroupIndicator₂ ⊥) * D.cl (subgroupIndicator₂ ⊥) = D.cl (subgroupIndicator₂ ⊥) := cl_indicator_mul_of_le D le_rfl
  have he : D.cl (subgroupIndicator₂ ⊥) * D.cl (subgroupIndicator₂ H₁) = D.cl (subgroupIndicator₂ ⊥) := cl_indicator_mul_of_le D bot_le
  have h11 : D.cl (subgroupIndicator₂ H₁) * D.cl (subgroupIndicator₂ H₁) = D.cl (subgroupIndicator₂ H₁) := cl_indicator_mul_of_le D le_rfl
  have hzz := (D.chr H₁ z₁ hz₁.1 hz₁.2).2
  have hZ := D.supp H₁ z₁ hz₁.1
  have f2' : D.cl (subgroupIndicator₂ ⊥) * z₁ * χ' = χ := f2
  have hzi : D.Inv H z₁ := by
    intro τ hτ
    have hci := conj_iff hnorm hτ
    have hz' : D.act τ z₁ ∈ D.X H₁ := by
      have := d9.2.2.2 τ z₁ hz₁
      rwa [conjSubgroup_eq_of_conj_mem hnorm hτ] at this
    have hs1 := d9.2.2.1 z₁ hz₁
    have hw : D.act τ z₁ * D.st z₁ ∈ D.X H₁ := (d9.2.2.1 _ hz').2 _ hs1.1
    have hc := (D.chr ⊥ χ' hχ'.1 hχ'.2).2
    have t : D.cl (subgroupIndicator₂ ⊥) * D.act τ z₁ * χ' = χ := by
      have t0 := congrArg (D.act τ) f2'
      rw [map_mul, map_mul, hIχ' τ hτ, hIχ τ hτ, act_ind D (conj_bot τ)] at t0
      exact t0
    have a1 : D.cl (subgroupIndicator₂ ⊥) * D.act τ z₁ = D.cl (subgroupIndicator₂ ⊥) * z₁ := by
      linear_combination D.st χ' * (t - f2') - D.cl (subgroupIndicator₂ ⊥) * (D.act τ z₁ - z₁) * hc
        - (D.act τ z₁ - z₁) * hee
    have rw1 : D.r ⊥ (D.act τ z₁ * D.st z₁) = D.cl (subgroupIndicator₂ ⊥) := by
      show D.cl (subgroupIndicator₂ ⊥) * (D.act τ z₁ * D.st z₁) = D.cl (subgroupIndicator₂ ⊥)
      linear_combination D.st z₁ * a1 + D.cl (subgroupIndicator₂ ⊥) * hzz + he
    obtain ⟨ψ, hψ⟩ := galois_exists_eq_cl_extendChar_of_isSolvable hB hG hC D _ H₁ rfl (solv hle hs) _ hw rw1
    have iB : D.act τ (D.r H₁ b) = D.r H₁ b := by rw [act_r D hci, D.inv H b hb.1 τ hτ]
    have iB' : D.act τ (D.r H₁ b') = D.r H₁ b' := by rw [act_r D hci, D.inv H b' hb'.1 τ hτ]
    have g1 : D.r H₁ b = D.act τ z₁ * D.r H₁ b' := by
      have t0 := congrArg (D.act τ) f1
      rwa [map_mul, iB, iB'] at t0
    have sB' := D.supp H₁ _ hb1'.1
    have fix : D.cl (ec H₁ ψ) * D.r H₁ b = D.r H₁ b := by
      rw [← hψ]
      linear_combination (D.act τ z₁ * D.st z₁) * f1 + D.act τ z₁ * D.r H₁ b' * hzz
        + D.act τ z₁ * sB' - g1
    have hψ1 : ψ = 1 := (hF Γ ⊥ A D) H₁ bot_le _ hb1.1 (by rw [hb1.2]; exact ca) ψ (fun x hx => by
      have : x = 1 := Subtype.ext (Subgroup.mem_bot.1 hx)
      rw [this]; simp) fix
    have hw1 : D.act τ z₁ * D.st z₁ = D.cl (subgroupIndicator₂ H₁) := by rw [hψ, hψ1, extendChar_one_eq_indicator]
    have hT := D.supp H₁ _ hz'.1
    linear_combination (-1 : A) * hT + hZ + z₁ * hw1 - D.act τ z₁ * hzz
  obtain ⟨z, hz, hrz⟩ := ((hC Γ ⊥ A D) p H₁ H bot_le hst).1 z₁ hz₁.1 hzi
  have hrz' : D.cl (subgroupIndicator₂ H₁) * z = z₁ := hrz
  have hu : D.u * D.cl (subgroupIndicator₂ H₁) = D.u := by rw [D.u_cl]; simp [subgroupIndicator₂, one_mem]
  have huz : D.u * z = D.u := by
    linear_combination (-z) * hu + D.u * hrz' + hz₁.2
  have hzX : z ∈ D.X H := ⟨hz, huz⟩
  have zb' := D.tw H z hz huz b' hb'.1
  have hrr : D.r H₁ (z * b') = D.r H₁ b := by
    have f1' : D.cl (subgroupIndicator₂ H₁) * b = z₁ * (D.cl (subgroupIndicator₂ H₁) * b') := f1
    show D.cl (subgroupIndicator₂ H₁) * (z * b') = D.cl (subgroupIndicator₂ H₁) * b
    linear_combination b' * hrz' - b' * hZ - f1'
  obtain ⟨ψ, -, hψ⟩ := ((hC Γ ⊥ A D) p H₁ H bot_le hst).2 (z * b') zb' b hb.1 (by rw [hrr]; exact hb1.1) hrr
  refine ⟨D.cl (ec H ψ) * z, ((c9.2.2.1 _ (c9.2.1 ψ)).2 _ hzX), by rw [mul_assoc]; exact hψ, ?_⟩
  have h1 : D.cl (subgroupIndicator₂ ⊥) * D.cl (ec H ψ) = D.cl (subgroupIndicator₂ ⊥) := by rw [← map_mul, indicator_bot_mul_extendChar]
  show D.cl (subgroupIndicator₂ ⊥) * (D.cl (ec H ψ) * z) * χ' = χ
  linear_combination z * χ' * h1 + f2' + χ' * (-z * he + D.cl (subgroupIndicator₂ ⊥) * hrz')

end TwistTransitivity

theorem galS (hB : Bas) (hG : CyclicQuotientStepsExist) (hC : Cyc) : SolvableGaloisCharacter :=
  fun Γ _ _ A _ _ D H hs => TwistTransitivity.galois_exists_eq_cl_extendChar_of_isSolvable hB hG hC D _ H rfl hs

theorem trans (hB : Bas) (hG : CyclicQuotientStepsExist) (hF : Free) (hC : Cyc) : Trans :=
  fun Γ _ _ A _ _ D H hs => TwistTransitivity.trans_aux hB hG hF hC D _ H rfl hs

theorem tors (hB : Bas) (hG : CyclicQuotientStepsExist) (hF : Free) (hC : Cyc) : Tors := by
  intro Γ _ _ A _ _ D H hs a ha b hb b' hb'
  have d9 := (hB Γ ⊥ A D).2.2.2.2.2.2.2.2 ⊥
  have c9 := (hB Γ ⊥ A D).2.2.2.2.2.2.2.2 H
  have sa := D.supp ⊥ a ha
  have hI : D.Inv H (D.cl (subgroupIndicator₂ ⊥)) := fun h _ => TwistTransitivity.act_ind D (TwistTransitivity.conj_bot h)
  obtain ⟨z, hz, e1, e2⟩ := TwistTransitivity.trans_aux hB hG hF hC D _ H rfl hs a ha _ d9.1 _ d9.1 hI hI b
    (by rw [sa]; exact hb) b' (by rw [sa]; exact hb')
  have hee : D.cl (subgroupIndicator₂ ⊥) * D.cl (subgroupIndicator₂ ⊥) = D.cl (subgroupIndicator₂ ⊥) := TwistTransitivity.cl_indicator_mul_of_le D le_rfl
  have e2' : D.cl (subgroupIndicator₂ ⊥) * z * D.cl (subgroupIndicator₂ ⊥) = D.cl (subgroupIndicator₂ ⊥) := e2
  have e3 : D.r ⊥ z = D.cl (subgroupIndicator₂ ⊥) := by
    show D.cl (subgroupIndicator₂ ⊥) * z = D.cl (subgroupIndicator₂ ⊥)
    linear_combination e2' - z * hee
  obtain ⟨ψ, hψ⟩ := TwistTransitivity.galois_exists_eq_cl_extendChar_of_isSolvable hB hG hC D _ H rfl hs z hz e3
  refine ⟨ψ, by rw [e1, hψ], ?_⟩
  intro ψ' hψ'
  have hb1 := D.supp H b' hb'.1
  have hη : D.cl (ec H (ψ' * ψ⁻¹)) * b = b := by
    have m : D.cl (ec H ψ⁻¹) * D.cl (ec H ψ) = D.cl (subgroupIndicator₂ H) := by
      have c1 : ψ⁻¹ * ψ = 1 := inv_mul_cancel ψ
      rw [← map_mul, TwistTransitivity.extendChar_mul_extendChar, c1, TwistTransitivity.extendChar_one_eq_indicator]
    have e4 : b = D.cl (ec H ψ) * b' := by rw [e1, hψ]
    rw [← TwistTransitivity.extendChar_mul_extendChar, map_mul]
    linear_combination D.cl (ec H ψ') * b' * m + D.cl (ec H ψ') * hb1 - hψ'
      + D.cl (ec H ψ') * D.cl (ec H ψ⁻¹) * e4
  have := (hF Γ ⊥ A D) H bot_le b hb.1 (by rw [hb.2]; exact ha) (ψ' * ψ⁻¹) (fun x hx => by
    have : x = 1 := Subtype.ext (Subgroup.mem_bot.1 hx)
    rw [this]; simp) hη
  exact mul_inv_eq_one.1 this

end NonSolubleDescent
end
end
section
open scoped Classical
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
noncomputable section
namespace NonSolubleDescent
namespace BrauerInducedCharacters
variable {Γ : Type} [Group Γ] [Fintype Γ]

theorem ec_conj_invariant (H : Subgroup Γ) (ψ : H →* ℂˣ) (h : H) (y : Γ) :
    ec H ψ ((h : Γ)⁻¹ * y * h) = ec H ψ y := by
  by_cases m : y ∈ H
  · have e := extendChar_apply_coe H ψ (h⁻¹ * ⟨y, m⟩ * h)
    simp only [Subgroup.coe_mul, Subgroup.coe_inv] at e
    rw [e, show ec H ψ y = ψ ⟨y, m⟩ from extendChar_apply_coe H ψ ⟨y, m⟩]
    simp only [map_mul, map_inv, Units.val_mul, Units.val_inv_eq_inv_val]
    have := (ψ h).ne_zero
    field_simp
  · rw [ec_eq_zero_of_notMem H ψ m, ec_eq_zero_of_notMem]
    intro c
    have := H.mul_mem (H.mul_mem h.2 c) (H.inv_mem h.2)
    exact m (by simpa [mul_assoc] using this)

theorem indChar_eq (H : Subgroup Γ) (ψ : H →* ℂˣ) (g : Γ) :
    SymmetricPowerDeduction.indChar H ψ g = inducedFunction ⊤ H (ec H ψ) g := by
  have := Fintype.ofFinite (Γ ⧸ H)
  have hc : (Nat.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Nat.card_pos.ne'
  let F : Γ → ℂ := fun x => ec H ψ (x⁻¹ * g * x)
  have a : inducedFunction ⊤ H (ec H ψ) g = (Nat.card H : ℂ)⁻¹ * ∑ x, F x := by
    simp only [inducedFunction]
    congr 1
    exact Fintype.sum_equiv Subgroup.topEquiv.toEquiv _ _ fun x => rfl
  let e : (Γ ⧸ H) × H → Γ := fun q => q.1.out * q.2
  have be : Function.Bijective e := by
    constructor
    · rintro ⟨q, h⟩ ⟨q', h'⟩ c
      have c' : q.out * (h : Γ) = q'.out * h' := c
      have q1 : q = q' := by
        rw [← q.out_eq, ← q'.out_eq]
        refine QuotientGroup.eq.2 ?_
        have : q.out⁻¹ * q'.out = h * (h' : Γ)⁻¹ := by
          rw [inv_mul_eq_iff_eq_mul, ← mul_assoc, eq_mul_inv_iff_mul_eq]
          exact c'.symm
        rw [this]
        exact H.mul_mem h.2 (H.inv_mem h'.2)
      subst q1
      exact Prod.ext rfl (Subtype.ext (mul_left_cancel c'))
    · intro x
      have m : (QuotientGroup.mk x : Γ ⧸ H).out⁻¹ * x ∈ H :=
        QuotientGroup.eq.1 (QuotientGroup.out_eq' _)
      exact ⟨(QuotientGroup.mk x, ⟨_, m⟩), by simp [e]⟩
  have b : ∑ x, F x = (Nat.card H : ℂ) * ∑ q : Γ ⧸ H, F q.out := by
    rw [← be.sum_comp, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    have : ∀ h : H, F (e (q, h)) = F q.out := fun h => by
      have := ec_conj_invariant H ψ h (q.out⁻¹ * g * q.out)
      simp only [F, e]
      rw [← this]
      congr 1
      group
    simp only [this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.card_eq_fintype_card]
  rw [a, b, inv_mul_cancel_left₀ hc]
  simp only [SymmetricPowerDeduction.indChar]
  rw [finsum_eq_sum_of_fintype]
  rfl

theorem core (N G : Subgroup Γ) [hN : N.Normal] (hNG : N ≤ G) (χ : N →* ℂˣ)
    (hi : ∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x) {I : Type} [Fintype I] (m : I → ℤ)
    (H : I → Subgroup Γ) (ψ : ∀ i, H i →* ℂˣ) (hHG : ∀ i, H i ≤ G) (f : Γ → ℂ)
    (ht : f = ∑ i, (m i : ℂ) • inducedFunction G (H i) (ec (H i) (ψ i)))
    (hf : ∀ x (n' : N), f (x * n') = χ n' * f x) :
    ∃ (I : Type) (_ : Fintype I) (m : I → ℤ) (H : I → Subgroup Γ) (ψ : ∀ i, H i →* ℂˣ),
      (∀ i, N ≤ H i ∧ H i ≤ G ∧ ∀ (x : N) (y : H i), (y : Γ) = x → ψ i y = χ x) ∧
      f = ∑ i, (m i : ℂ) • inducedFunction G (H i) (ec (H i) (ψ i)) ∧
      ∑ x, f x = Nat.card G * ((∑ i with ψ i = 1, m i : ℤ) : ℂ) := by
  have hP : f = ∑ i, (m i : ℂ) • P N χ (inducedFunction G (H i) (ec (H i) (ψ i))) := by
    rw [← P_sum, ← ht, P_fix N χ _ hf]
  have ex : ∀ i : {i // lam (H i) N (ψ i) χ = 1}, ∃ ψ' : (H i ⊔ N : Subgroup Γ) →* ℂˣ,
      ∀ (k : H i) (n : N) (y : (H i ⊔ N : Subgroup Γ)), (y : Γ) = k * n → ψ' y = ψ i k * χ n :=
    fun i => ext_chr (H i) N (ψ i) χ (fun h hh => hi h (hHG i hh)) i.2
  choose ψ' hs using ex
  have hfin : f = ∑ i : {i // lam (H i) N (ψ i) χ = 1}, ((m i : ℤ) : ℂ) •
      inducedFunction G (H i ⊔ N) (ec (H i ⊔ N) (ψ' i)) := by
    have z : ∀ i, ¬ lam (H i) N (ψ i) χ = 1 →
        (m i : ℂ) • P N χ (inducedFunction G (H i) (ec (H i) (ψ i))) = 0 := fun i b => by
      rw [P_bad G (H i) N (ψ i) χ hi b, smul_zero]
    rw [hP, sum_good (fun i => lam (H i) N (ψ i) χ = 1) _ z]
    exact Finset.sum_congr rfl fun i _ => by rw [P_good G (H i) N (ψ i) χ hi i.2 (ψ' i) (hs i)]
  refine ⟨{i // lam (H i) N (ψ i) χ = 1}, inferInstance, fun i => m i, fun i => H i ⊔ N, ψ',
    fun i => ⟨le_sup_right, sup_le (hHG i) hNG, fun x y e => ?_⟩, hfin, count G _ _ ψ' _ hfin⟩
  have := hs i 1 x y (by simp [e])
  simpa using this

end BrauerInducedCharacters
open BrauerInducedCharacters

theorem br0 : BrauerInductionSolvable := fun Γ _ _ => by
  obtain ⟨I, hI, m, H, ψ, hs, hsum⟩ := WeilDeligneTheory.brauer0 Γ
  have h1 : (1 : Γ → ℂ) = ∑ i, (m i : ℂ) • inducedFunction ⊤ (H i) (ec (H i) (ψ i)) := by
    funext g
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.one_apply, ← indChar_eq]
    exact (hsum g).symm
  refine ⟨I, hI, m, H, ψ, hs, h1.symm, ?_⟩
  have c := count ⊤ m H ψ 1 h1
  have c0 : (Fintype.card Γ : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  rw [Subgroup.card_top] at c
  simp only [Pi.one_apply, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    Nat.card_eq_fintype_card] at c
  have := mul_left_cancel₀ c0 (c.symm.trans (mul_one _).symm)
  exact_mod_cast this

theorem brN : BrN := fun Γ _ _ N G hN hNG χ n θ hn hsc => by
  have hi : ∀ g ∈ G, ∀ x y : N, (y : Γ) = g * x * g⁻¹ → χ y = χ x := by
    intro g hg x y e
    have t1 := hsc x ⟨x, hNG x.2⟩ rfl
    have t2 := hsc y ⟨y, hNG y.2⟩ rfl
    have t3 : (⟨y, hNG y.2⟩ : G) = ⟨g, hg⟩ * ⟨x, hNG x.2⟩ * ⟨g, hg⟩⁻¹ := Subtype.ext e
    rw [t3, map_mul, map_mul, t1, Matrix.mul_smul, mul_one, Matrix.smul_mul, ← map_mul,
      mul_inv_cancel, map_one] at t2
    have t4 := congrFun (congrFun t2 ⟨0, hn⟩) ⟨0, hn⟩
    simp only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one] at t4
    exact (Units.ext t4).symm
  obtain ⟨I, hI, m, K, φ, hsum⟩ := WeilDeligneTheory.brauer G n θ
  let H : I → Subgroup Γ := fun i => mp G (K i)
  let ψ : ∀ i, H i →* ℂˣ := fun i => mq G (K i) (φ i)
  have hHG : ∀ i, H i ≤ G := fun i => mp_le G (K i)
  have ht : trF G θ = ∑ i, (m i : ℂ) • inducedFunction G (H i) (ec (H i) (ψ i)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ G
    · have := hsum ⟨x, hx⟩
      simp only [indChar_eq, ← tr_ind] at this
      simpa [trF, e0, hx] using this.symm
    · simp [trF, e0, hx, tr_out G _ (hHG _) _ hx]
  have hf : ∀ x (n' : N), trF G θ (x * n') = χ n' * trF G θ x := by
    intro x n'
    by_cases hx : x ∈ G
    · have hxn : x * n' ∈ G := G.mul_mem hx (hNG n'.2)
      have e : (⟨x * n', hxn⟩ : G) = ⟨x, hx⟩ * ⟨n', hNG n'.2⟩ := rfl
      simp only [trF, e0, dif_pos hx, dif_pos hxn]
      rw [e, map_mul, hsc n' ⟨n', hNG n'.2⟩ rfl, Matrix.mul_smul, mul_one, Matrix.trace_smul]
      simp
    · have hxn : x * n' ∉ G := fun c => hx ((Subgroup.mul_mem_cancel_right G (hNG n'.2)).1 c)
      simp [trF, e0, hx, hxn]
  exact core N G hNG χ hi m H ψ hHG _ ht hf
end NonSolubleDescent
end
end
section
namespace NonSolubleDescent.A
theorem fr : Free := free bas gp
theorem cy : Cyc := cyc bas gp
theorem gs : SolvableGaloisCharacter := galS bas gp cy
theorem tr : Trans := trans bas gp fr cy
theorem to' : Tors := tors bas gp fr cy
theorem desc : FormalDescent := formalDescent_holds (st2 bas gp fr cy gs tr) (st3 bas tr) (st4 bas to' orbitTransferSum_holds) (familyFromPGroupFamilies_holds bas gp cy to' stableCharactersExtend_holds) (st5 bas fr br0) bas
theorem fib : FormalFibres := formalFibres_holds bas fr brN rp
theorem crc : CRc := cRc bas
end NonSolubleDescent.A
end
section
namespace NonSolubleDescent.B
theorem O : TotallyRealFunctoriality.Open := LocalLanglandsCorrespondence.LocalLanglandsMain.op LocalLanglandsCorrespondence.Top.coh
theorem I : AutomorphicTensorProduct.In := O.core.gl
theorem fi : FsI := fsI fsA
theorem au : AuA := auA I
theorem ag : AuG := auG SolubleTowers.art fsA
theorem ia : ClassFunctionEmbeddingProperties := inA fsA fsR au ag fl
theorem ins : Inst := inst ia (inB fsA fsR fi au fl ia O.aiW O.bcW) (inC exE fsA fi au fl ia BaseChangeAndInduction.Main.poleX I.smo)
  (inD fsA fsR fi au fl ia O.aiW O.bcW)
theorem fib : CuspFormFibres := cuspFormFibres_holds A.fib bas ins (modEx fsA) fsA au fl
theorem rd (hT : TwistedTraceFormulaCriterion) : Red := red hT I O.bcW O.op4.op3.X2' (WeilDeligneTheory.solvableExtPrescribedCompletions_of_cft_of_cheb ClassFieldsTheory.classFieldTheory_of_reciprocity ClassFieldsTheory.chebotarev_holds₂) LocalLanglandsCorrespondence.Top.localLanglands_supercuspidal LocalLanglandsCorrespondence.M.rs LocalLanglandsCorrespondence.M.rf LocalLanglandsCorrespondence.galA
  LocalLanglandsCorrespondence.M.is au hCj
theorem desc (hT : TwistedTraceFormulaCriterion) : CuspFormDescent₂ := cuspFormDescent_holds A.desc A.crc ins (inR (hilbertNinetyDichotomy_of_extC (SolubleTowers.extC SolubleTowers.extA)) (rd hT) fsA fsR au hCj fl I I.smo)
  (modEx fsA) invariantCharNormTimesFiniteOrder_holds fsA fsR au ag hCj fl
end NonSolubleDescent.B
end
