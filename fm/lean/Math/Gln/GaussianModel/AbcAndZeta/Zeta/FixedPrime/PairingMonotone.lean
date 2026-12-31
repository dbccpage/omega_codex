import Gln.GaussianModel.AbcAndZeta.Lift.FullNorm.ShearSwap
later_mathlib

open Function Discrete CatZeroCone EuclideanCone NumberField ModP DigitProfile Module Filter
  LatticeBox
open scoped NNReal RealInnerProductSpace

noncomputable section

namespace FiltrationCone

variable {L : Type} [Field L] [NumberField L] {X : FiltrationCone L} {Λ κ β : Type} [CommRing Λ]
  [Fintype κ] [DecidableEq κ] {P : ResiduePoint (𝓞 L)} {B : LocalPairing X P}
      {C : SplittingHoms L Λ κ}
  {ω : Basis κ ℤ Λ} {p m : ℕ} {s : ℝ≥0} {a b : κ → DigitProfile} {V : SampleSpace → Λ}
  {Z : SampleSpace → β} {y : X}

omit [Fintype κ] [DecidableEq κ] in
theorem EqOneOnSupport.add {γ} (ha : EqOneOnSupport γ a) (hb : EqOneOnSupport γ b) :
    EqOneOnSupport γ (a + b) :=
  fun k j μ ne => (not_and_or.1 (add_eq_zero.not.1 ne)).elim (ha k j μ) (hb k j μ)

omit [Fintype κ] [DecidableEq κ] in
theorem IsWindowSum.eqOneOnSupport_smul {γ} (h : IsWindowSum p m γ) :
    EqOneOnSupport γ (s • fun _ : κ => γ) :=
  fun k j μ ne => (h.isIndicator k j μ).resolve_left (right_ne_zero_of_mul ne)

omit [DecidableEq κ] in
theorem SplittingHoms.neg_profileMass_le (ha : ∀ k, (a k).IsCompactlySupported) (hV : IsLocal V)
    (reads : IsOppositeInfo Z y) :
    -profileMass a ≤ ⟪C.digitPoint X a V, y⟫ :=
  X.neg_profileMass_le_inner_digitPoint_of_isOppositeInfo ha (hV.comp _) reads

theorem LocalPairing.pair_info_le_inner [IsCentered y] (flat : Uniform Z) (hy : DependsOnVar y Z) :
    B.pair (info X Z) y ≤ ⟪info X Z, y⟫ := by
  obtain ⟨o, reads⟩ := flat.exists_isOppositeInfo X
  exact (B.pair_le_inner_red ..).trans
    (P.preservesInner_of_splits (P.isOpposite_red reads) (reads.splits hy)).symm

theorem HasWindowModulus.inner_digitPoint_nonneg (ha : HasWindowModulus p m a)
    (hV : UniformMod ω m V Z) [IsCentered y] (hy : IsFinitelySupported y) :
    0 ≤ ⟪C.digitPoint X a V, y⟫ :=
  inner_comm y _ ▸ (ha.hasFullNorm_hom hV).inner_digitPoint_nonneg hy

namespace LocalFrame

open ResiduePoint

variable {Φ : LocalFrame X Λ κ κ} {q : ℕ} {γ : DigitProfile} {r r' u v : κ → DigitProfile}
  {U W : SampleSpace → Λ} {x : X} [IsCentered x] [IsCentered y]

local notation "ζ" => SplittingHoms.digitPoint (toSplittingHoms Φ) X
local notation "red" => ResiduePoint.red (place Φ)

variable (Φ q γ u) in
structure IsCentral : Prop where
  isWindowSum : IsWindowSum Φ.p q γ
  exists_add : ∃ (v : _) (s : ℝ≥0), u + v = s • (fun _ => γ) ∧
    ∀ {V}, UniformMod Φ.basis q V → Φ.PreservesInner (ζ u V) (ζ v V)

omit [DecidableEq κ] in
theorem _root_.FiltrationCone.IsWindowSum.isCentral (h : IsWindowSum Φ.p q γ) :
    Φ.IsCentral q γ fun _ => γ :=
  ⟨h, 0, 1, by simp, fun _ => by simp [PreservesInner, Φ.digitPoint_zero]⟩

theorem _root_.FiltrationCone.IsWindowSum.exists_isOpposite (h : IsWindowSum Φ.p q γ)
    (hW : UniformMod Φ.basis q W Z) : ∃ n', IsOpposite (red (ζ (fun _ => γ) W)) (red n') ∧
    (∀ x [IsCentered x], DependsOnVar x Z → 0 ≤ ⟪x, n'⟫) ∧
    ∀ r, EqOneOnSupport γ r → Splits (ζ (fun _ => γ) W) n' (ζ r W) := by
  obtain ⟨_, T, f, joint, rfl⟩ := hW.uniform.exists_eq_comp_of_independent hW.independent
  obtain ⟨o, reads⟩ := joint.exists_isOppositeInfo X
  have opposite : IsOpposite (red (ζ (fun _ => γ) W)) (red (info X T ∔ o)) := by
    simpa only [← h.reducedDigitPoint_digitPoint hW] using! Φ.isOpposite_red_info reads joint
  refine ⟨_, opposite, fun x _ hx => reads.inner_info_coneAdd_nonneg joint.independent
    (hx.mono (.comp_left .rfl f)), fun r hr => ?_⟩
  have covers : HasWindowModulus Φ.p q (r + fun _ => γ) :=
    ⟨γ, h, hr.add fun k j μ => (h.isIndicator k j μ).resolve_left⟩
  have gain : ⟪ζ r W, ζ (fun _ => γ) W⟫ = profileMass r := by
    rw [covers.inner_digitPoint_eq_profileInner hW, hr.profileInner_eq_profileMass]
  have loss := calc 0 + -profileMass r
    _ ≤ ⟪info X T, ζ r W⟫ + ⟪ζ r W, o⟫ :=
        add_le_add (inner_info_nonneg joint.snd (Φ.isFinitelySupported_digitPoint hW.isLocal))
          (Φ.neg_profileMass_le covers.left_of_add.isCompactlySupported hW.isLocal reads)
    _ ≤ ⟪ζ r W, info X T ∔ o⟫ := by grw [inner_comm, inner_add_inner_le]
  exact ((Φ.isOpposite_of_red opposite).inner_add_inner_nonpos _).antisymm (by linarith)

namespace IsCentral

variable (h : Φ.IsCentral q γ u)
include h

omit [DecidableEq κ] in
theorem smul (t : ℝ≥0) : Φ.IsCentral q γ (t • u) :=
  let ⟨v, s, sum, kept⟩ := h.exists_add
  ⟨h.isWindowSum, t • v, t * s, by rw [← smul_add, sum, mul_smul],
    fun hV => by simpa only [Φ.digitPoint_smul] using (((kept hV).smul t).symm.smul t).symm⟩

omit [DecidableEq κ] in
theorem eqOneOnSupport : EqOneOnSupport γ u :=
  let ⟨_, _, sum, _⟩ := h.exists_add
  h.isWindowSum.eqOneOnSupport_smul.of_le (sum.le.trans' (by simp))

variable (hW : UniformMod Φ.basis q W Z)
include hW

theorem exists_isOpposite : ∃ z', IsOpposite (red (ζ u W)) (red z') ∧
    (∀ x [IsCentered x], DependsOnVar x Z → 0 ≤ ⟪x, z'⟫) ∧
    ∀ r, EqOneOnSupport γ r → Splits (ζ u W) z' (ζ r W) := by
  obtain ⟨v, s, sum, kept⟩ := h.exists_add
  obtain ⟨o, opposite, acute, splits⟩ := h.isWindowSum.exists_isOpposite hW
  let n := ζ (u + v) W
  let n' := s • o
  let z' := ζ v W ∔ n'
  replace opposite : IsOpposite (red n) (red n') := by
    simpa only [n, n', sum, Φ.digitPoint_smul, Φ.red_smul] using opposite.smul s
  replace splits {r} (hr : EqOneOnSupport γ r) : Splits n n' (ζ r W) := by
    simpa only [n, sum, Φ.digitPoint_smul] using (splits r hr).smul_pair s
  have under : EqOneOnSupport γ (u + v) := sum ▸ h.isWindowSum.eqOneOnSupport_smul
  have covers {r} (hr : EqOneOnSupport γ r) : HasWindowModulus Φ.p q (r + (u + v)) :=
    ⟨γ, h.isWindowSum, hr.add under⟩
  have adds : red (ζ u W) ∔ red (ζ v W) = red n := by
    rw [← (kept hW.unconditional).red_coneAdd, ← (covers under).right.digitPoint_add hW]
  have reverse : IsOpposite (red (ζ u W)) (red z') := isOpposite_red_coneAdd opposite
    (splits (under.of_le (by simp))) (splits (under.of_le (by simp))) adds
  refine ⟨z', reverse, fun x _ hx => ?_,
    fun r hr => (splits hr).of_inner_le (Φ.isOpposite_of_red reverse) ?_⟩
  · calc 0 ≤ ⟪ζ v W, x⟫ + s * ⟪x, o⟫ :=
          add_nonneg ((covers under).right.right.inner_digitPoint_nonneg hW
            (hx.isFinitelySupported hW.independent.right)) (mul_nonneg s.2 (acute x hx))
      _ ≤ ⟪x, z'⟫ := by grw [← inner_add_inner_le, EuclideanCone.inner_smul_right, inner_comm]
  · have product {e} (le : e ≤ u + v) : ⟪ζ r W, ζ e W⟫ = profileInner r e :=
      ((covers hr).of_le (by gcongr)).inner_digitPoint_eq_profileInner hW
    show ⟪ζ r W, n⟫ ≤ ⟪ζ r W, ζ u W⟫ + ⟪ζ r W, ζ v W⟫
    simp [n, product, profileInner_add_right (covers hr).left_of_add.isCompactlySupported]

theorem exists_isOpposite_splits_coneAdd : ∃ z', IsOpposite (red (ζ u W)) (red z') ∧
    ∀ {x r} [IsCentered x], DependsOnVar x Z → EqOneOnSupport γ r → letI w := x ∔ ζ r W
      Splits (ζ u W) z' w ∧ x ∔ ζ (r + u) W = w ∔ ζ u W ∧ ⟪w, ζ u W⟫ = profileInner r u := by
  obtain ⟨z', opposite, acute, splits⟩ := h.exists_isOpposite hW
  refine ⟨z', opposite, fun {x r _} hx hr => ?_⟩
  set z := ζ u W
  have line : IsOpposite z z' := Φ.isOpposite_of_red opposite
  have covers : HasWindowModulus Φ.p q (r + u) := ⟨γ, h.isWindowSum, hr.add h.eqOneOnSupport⟩
  have nonneg : 0 ≤ ⟪z, x⟫ :=
    covers.right.inner_digitPoint_nonneg hW (hx.isFinitelySupported hW.independent.right)
  have nonpos : ⟪x, z⟫ + ⟪x, z'⟫ ≤ 0 := line.inner_add_inner_nonpos x
  have unseen : ⟪z, x⟫ = 0 := by linarith [acute x hx, inner_comm x z]
  have split : Splits z z' x := nonpos.antisymm (by linarith [acute x hx, inner_comm x z])
  refine ⟨split.coneAdd line (splits r hr), ?_, ?_⟩
  · rw [covers.digitPoint_add hW, split.coneAdd_assoc line (splits r hr)]
  · rw [inner_comm, split.inner_left_coneAdd line (splits r hr), unseen, zero_add, inner_comm,
      covers.inner_digitPoint_eq_profileInner hW]

theorem pairing_add (B : LocalPairing X Φ.place) (hx : DependsOnVar x Z) (hy : DependsOnVar y Z)
    (hr : EqOneOnSupport γ r) (hr' : EqOneOnSupport γ r') :
    B.pair (y ∔ ζ r' W) (x ∔ ζ (r + u) W) =
      B.pair (y ∔ ζ r' W) (x ∔ ζ r W) + profileInner r' u := by
  obtain ⟨z', opposite, all⟩ := h.exists_isOpposite_splits_coneAdd hW
  obtain ⟨split, sum, -⟩ := all hx hr
  obtain ⟨split', -, product⟩ := all hy hr'
  rw [sum, B.pairing_coneAdd opposite split split', product]

theorem pairing_le_pairing_add (B : LocalPairing X Φ.place) (hx : DependsOnVar x Z)
    (hr : EqOneOnSupport γ r) (hy : IsFinitelySupported y) :
    B.pair y (x ∔ ζ r W) ≤ B.pair y (x ∔ ζ (r + u) W) := by
  obtain ⟨z', opposite, all⟩ := h.exists_isOpposite_splits_coneAdd hW
  obtain ⟨split, sum, -⟩ := all hx hr
  have acute : 0 ≤ ⟪ζ u W, y⟫ :=
    HasWindowModulus.inner_digitPoint_nonneg ⟨γ, h.isWindowSum, h.eqOneOnSupport⟩ hW hy
  calc _ ≤ B.pair y (x ∔ ζ r W) + ⟪y, ζ u W⟫ := by grw [inner_comm, ← acute, add_zero]
    _ ≤ B.pair y (x ∔ ζ r W ∔ ζ u W) :=
        B.le_pairing_coneAdd_right y (Φ.preservesInner_of_splits opposite split)
    _ = _ := by rw [sum]

theorem inner_red_coneAdd (hx : DependsOnVar x Z) (hy : DependsOnVar y Z)
    (hr : EqOneOnSupport γ r) :
    ⟪red (y ∔ ζ r W), red (x ∔ ζ u W)⟫ = ⟪red (y ∔ ζ r W), red x⟫ + profileInner r u := by
  simpa [reducedPairing_pair, Φ.digitPoint_zero] using
    h.pairing_add hW (Φ.reducedPairing X) hx hy (hr.of_le zero_le) hr

theorem pairing_coneAdd (B : LocalPairing X Φ.place) (hx : DependsOnVar x Z)
    (hy : DependsOnVar y Z) : B.pair y (x ∔ ζ u W) = B.pair y x := by
  have under := h.eqOneOnSupport.of_le zero_le
  simpa [Φ.digitPoint_zero, profileInner, logInner] using h.pairing_add hW B hx hy under under

theorem inner_red_coneAdd_eq (hx : DependsOnVar x Z) (hy : DependsOnVar y Z) :
    ⟪red y, red (x ∔ ζ u W)⟫ = ⟪red y, red x⟫ := by
  simpa only [reducedPairing_pair] using h.pairing_coneAdd hW (Φ.reducedPairing X) hx hy

theorem preservesInner_add (hr : EqOneOnSupport γ r) (hr' : EqOneOnSupport γ r')
    (kept : Φ.PreservesInner (ζ r' W) (ζ r W)) : Φ.PreservesInner (ζ r' W) (ζ (r + u) W) := by
  have covers : HasWindowModulus Φ.p q (r' + (r + u)) :=
    ⟨γ, h.isWindowSum, hr'.add (hr.add h.eqOneOnSupport)⟩
  calc ⟪red (ζ r' W), red (ζ (r + u) W)⟫ = ⟪red (ζ r' W), red (ζ r W)⟫ + profileInner r' u := by
        simpa [reducedPairing_pair] using
          h.pairing_add hW (Φ.reducedPairing X) (.zero _) (.zero _) hr hr'
    _ = profileInner r' r + profileInner r' u := by
        rw [kept.inner_red_eq, (covers.of_le (by simp)).inner_digitPoint_eq_profileInner hW]
    _ ≤ ⟪ζ r' W, ζ (r + u) W⟫ := by
        rw [covers.inner_digitPoint_eq_profileInner hW,
          profileInner_add_right covers.left_of_add.isCompactlySupported]

theorem preservesInner (hr : EqOneOnSupport γ r) : Φ.PreservesInner (ζ r W) (ζ u W) := by
  simpa using h.preservesInner_add hW (hr.of_le zero_le) hr
    (by simp [PreservesInner, Φ.digitPoint_zero])

omit hW in
theorem add {u'} (h' : Φ.IsCentral q γ u') : Φ.IsCentral q γ (u + u') := by
  obtain ⟨v, s, sum, -⟩ := h.exists_add
  obtain ⟨v', s', sum', -⟩ := h'.exists_add
  have total : u + u' + (v + v') = (s + s') • fun _ => γ := by
    rw [add_add_add_comm, sum, sum', add_smul]
  have under : EqOneOnSupport γ (v + v') :=
    h.isWindowSum.eqOneOnSupport_smul.of_le (total.le.trans' (by simp))
  exact ⟨h.isWindowSum, v + v', s + s', total, fun hV =>
    (h'.preservesInner_add hV h.eqOneOnSupport under (h.preservesInner hV under)).symm⟩

end IsCentral

theorem inner_red_congr (covers : HasWindowModulus Φ.p m (a + b)) {V'}
    (hV : UniformMod Φ.basis m V) (hV' : UniformMod Φ.basis m V') :
    ⟪red (ζ a V), red (ζ b V)⟫ = ⟪red (ζ a V'), red (ζ b V')⟫ := by
  suffices ∀ {V D}, UniformMod Φ.basis m V → UniformMod Φ.basis m D → Independent V D →
      ⟪red (ζ a V), red (ζ b V)⟫ = ⟪red (ζ a D), red (ζ b D)⟫ by
    obtain ⟨D, hD, fresh⟩ := hV.exists_independent (hV.isLocal.prodMk hV'.isLocal)
    rw [this hV hD.unconditional fresh.of_pair_left.symm,
      this hV' hD.unconditional fresh.of_pair_right.symm]
  intro V D hV hD indep
  obtain ⟨γ, fills, under⟩ := covers
  obtain ⟨s, le⟩ := (exists_le_smul_one (a + b)).imp fun _ => under.le_smul
  set c := s • fun _ : κ => γ
  let W := V - D
  have central : Φ.IsCentral m γ c := fills.isCentral.smul s
  have beside {U} (given : UniformMod Φ.basis m W U) :
      ⟪red (ζ a U ∔ ζ c W), red (ζ b U ∔ ζ c W)⟫ =
        ⟪red (ζ a U), red (ζ b U)⟫ + profileInner c c := by
    have on_U {e} : DependsOnVar (ζ e U) U := Φ.dependsOnVar_digitPoint
    rw [central.inner_red_coneAdd given on_U on_U central.eqOneOnSupport, inner_comm,
      central.inner_red_coneAdd_eq given on_U on_U, inner_comm]
  have given_D : UniformMod Φ.basis m W D := (hV.of_independent indep).sub .rfl
  have move {e} (le : e ≤ c) : ζ e V ∔ ζ c W = ζ e D ∔ ζ c W := by
    simpa [W, coneAdd_comm] using (fills.hasWindowModulus.smul s).coneAdd_digitPoint_add_smul le
      (hD.prodMk given_D .rfl).swap 1
  refine add_right_cancel (b := profileInner c c) ?_
  calc _ = ⟪red (ζ a V ∔ ζ c W), red (ζ b V ∔ ζ c W)⟫ :=
        (beside ((hD.of_independent indep.symm).sub_left .rfl)).symm
    _ = ⟪red (ζ a D ∔ ζ c W), red (ζ b D ∔ ζ c W)⟫ := by
        rw [move (le.trans' (by simp)), move (le.trans' (by simp))]
    _ = _ := beside given_D

theorem inner_red_coneAdd_congr {a' b'} (covers : HasWindowModulus Φ.p m (a + b + (a' + b')))
    {V' U'} (joint : UniformMod (Φ.basis.prod Φ.basis) m (pair V U))
    (joint' : UniformMod (Φ.basis.prod Φ.basis) m (pair V' U')) :
    ⟪red (ζ a V ∔ ζ b U), red (ζ a' V ∔ ζ b' U)⟫ =
      ⟪red (ζ a V' ∔ ζ b U'), red (ζ a' V' ∔ ζ b' U')⟫ := by
  let Ψ : LocalFrame X (Λ × Λ) (κ ⊕ κ) (κ ⊕ κ) := ⟨Φ.prod, Φ.place, Φ.basis.prod Φ.basis⟩
  obtain ⟨γ, fills, under⟩ := covers
  have left : EqOneOnSupport γ (a + a') := under.of_le (by gcongr <;> simp)
  have right : EqOneOnSupport γ (b + b') := under.of_le (by gcongr <;> simp)
  have both : HasWindowModulus Φ.p m (Sum.elim a b + Sum.elim a' b') :=
    ⟨γ, fills, Sum.rec left right⟩
  have split {a b V U} (covers : HasWindowModulus Φ.p m (Sum.elim a b))
      (joint : UniformMod Ψ.basis m (pair V U)) :
      Ψ.digitPoint X (Sum.elim a b) (pair V U) = ζ a V ∔ ζ b U :=
    HasFullNorm.digitPoint_sumElim (covers.hasFullNorm_hom (C := Φ.prod) joint)
  rw [← split both.left_of_add joint, ← split both.right joint, ← split both.left_of_add joint',
    ← split both.right joint']
  exact Ψ.inner_red_congr both joint joint'

variable (Φ m b) in
structure IsPairingNonincreasing : Prop where
  hasWindowModulus : HasWindowModulus Φ.p m b
  pairing_le : ∀ (B : LocalPairing X Φ.place) {W β} {Z : SampleSpace → β} {x y}
    [IsCentered x] [IsCentered y], UniformMod Φ.basis m W Z → DependsOnVar x Z → DependsOnVar y Z →
      B.pair y (x ∔ ζ b W) ≤ B.pair y x

namespace IsPairingNonincreasing

omit [DecidableEq κ] in
theorem zero (covers : HasWindowModulus Φ.p m a) : Φ.IsPairingNonincreasing m 0 :=
  ⟨covers.of_le zero_le, by simp [Φ.digitPoint_zero]⟩

variable (hb : Φ.IsPairingNonincreasing m b)
include hb

theorem add (hu : Φ.IsCentral q γ u) (dvd : q ∣ m) (under : EqOneOnSupport γ b)
    (covers : HasWindowModulus Φ.p m (b + u)) : Φ.IsPairingNonincreasing m (b + u) := by
  refine ⟨covers, fun B W _ Z x y _ _ hW hx hy => (hb.pairing_le B hW hx hy).trans' (le_of_eq ?_)⟩
  simpa [Φ.digitPoint_zero, profileInner, logInner] using
    hu.pairing_add (hW.mono dvd .rfl) B hx hy under (under.of_le zero_le)

theorem pairing_mono (B : LocalPairing X Φ.place) (ha : HasWindowModulus Φ.p m a) (le : b ≤ a)
    (hV : UniformMod Φ.basis m V Z) (hy : IsFinitelySupported y) :
    B.pair y (ζ b V) ≤ B.pair y (ζ a V) := by
  obtain ⟨I, hI⟩ := id hy
  obtain ⟨S, hS, fresh⟩ := hV.exists_independent (hV.isLocal.prodMk (isLocal_pattern I))
  obtain ⟨γ, fills, under⟩ := id ha
  obtain ⟨s, a_le⟩ := (exists_le_smul_one a).imp fun _ => under.le_smul
  set c := s • fun _ : κ => γ
  have central : Φ.IsCentral m γ c := fills.isCentral.smul s
  have b_under := under.of_le le
  have raised : HasWindowModulus Φ.p m (b + c) := ⟨γ, fills, b_under.add central.eqOneOnSupport⟩
  let W := V - S
  have V_given : UniformMod Φ.basis m V S := hV.of_independent fresh.of_pair_left.symm
  have W_given : UniformMod Φ.basis m W S := V_given.sub .rfl
  have on_S : DependsOnVar (ζ a S) S := Φ.dependsOnVar_digitPoint
  have obtuse : ⟪red (ζ a S), red (ζ b V)⟫ ≤ 0 := by
    simpa [reducedPairing_pair] using hb.pairing_le (Φ.reducedPairing X) V_given (.zero _) on_S
  have kept : Φ.PreservesInner (ζ a S) (ζ b V) :=
    obtuse.trans (ha.inner_digitPoint_nonneg hS (Φ.isFinitelySupported_digitPoint hV.isLocal))
  calc B.pair y (ζ b V) ≤ B.pair y (ζ b V ∔ ζ a S) := by
        grw [← B.le_pairing_coneAdd_right y kept.symm, inner_comm,
          ← ha.inner_digitPoint_nonneg hS hy, add_zero]
    _ = B.pair y (ζ a S ∔ ζ b W) := by
        rw [coneAdd_comm, ← ha.coneAdd_digitPoint_add_smul le (hS.prodMk W_given .rfl) 1, one_smul,
          sub_add_cancel]
    _ ≤ B.pair y (ζ a S ∔ ζ (b + c) W) := central.pairing_le_pairing_add W_given B on_S b_under hy
    _ = B.pair y (ζ a V ∔ ζ (b + c) W) := by
        rw [coneAdd_comm, ← raised.coneAdd_digitPoint_add_smul (a_le.trans (by simp))
          (hS.prodMk W_given .rfl).swap 1, one_smul, add_sub_cancel, coneAdd_comm]
    _ ≤ B.pair y (ζ a V) := (hb.add central dvd_rfl b_under raised).pairing_le B
        (hS.sub_left (factorsThrough_pair_left ..)) (Φ.dependsOnVar_digitPoint.pair_left _)
        (hI.pair_right V)

end IsPairingNonincreasing

end LocalFrame

end FiltrationCone
