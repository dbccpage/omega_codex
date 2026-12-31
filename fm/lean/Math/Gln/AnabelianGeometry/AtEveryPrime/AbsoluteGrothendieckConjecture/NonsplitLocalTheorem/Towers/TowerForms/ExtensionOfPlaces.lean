import Gln.AnabelianGeometry.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.TowerForms.ExtensionOfPlaces
import Gln.AnabelianGeometry.AtEveryPrime.AbsoluteGrothendieckConjecture.NonsplitLocalTheorem.Towers.GaussFields.GaussPointClasses

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime]
variable {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_place_over_fixedField_place₄_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (b : Place (Qb p) (T.M V)) :
    ∃ O : Place (Qb p) T.KK, O.1.comap (algebraMap (T.M V) T.KK) = b.1 := by
  obtain ⟨O, hO⟩ := exists_valuationSubring_comap_eq₁₆ (algebraMap (T.M V) T.KK) b.1
  refine ⟨⟨O, fun c => ?_, fun h => ?_⟩, hO⟩
  · have h1 : algebraMap (Qb p) (T.M V) c ∈ b.1 := b.2.1 c
    rw [← hO, ValuationSubring.mem_comap] at h1
    exact h1
  · apply b.2.2
    rw [← hO, h]
    ext z
    simp

theorem tower_action_eq_act_of_mem_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) :
    T.a d z = T.act ⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d, hd⟩ z := dif_pos hd

theorem tower_action_mul_apply₃_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (z : T.KK) :
    T.a (d * d') z = T.a d (T.a d' z) := by
  have h : d * d' ∈ T.D := T.D.mul_mem hd hd'
  rw [tower_action_eq_act_of_mem_atEveryPrime h, tower_action_eq_act_of_mem_atEveryPrime hd, tower_action_eq_act_of_mem_atEveryPrime hd']
  have : (⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (d * d'), h⟩ : T.E) = ⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d, hd⟩ * ⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d', hd'⟩ :=
    Subtype.ext (map_mul CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d d')
  rw [this, map_mul]
  rfl

theorem tower_action_one_apply_atEveryPrime (T : Pre0AtEveryPrime A) (z : T.KK) : T.a 1 z = z := by
  have h : (1 : X.F) ∈ T.D := T.D.one_mem
  rw [tower_action_eq_act_of_mem_atEveryPrime h]
  have : (⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl 1, h⟩ : T.E) = 1 := Subtype.ext (map_one CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl)
  rw [this, map_one]
  rfl

theorem tower_action_apply_inv_atEveryPrime {T : Pre0AtEveryPrime A} {d : X.F} (hd : d ∈ T.D) (z : T.KK) : T.a d (T.a d⁻¹ z) = z := by
  rw [← tower_action_mul_apply₃_atEveryPrime hd (T.D.inv_mem hd), mul_inv_cancel, tower_action_one_apply_atEveryPrime]

theorem tower_action_faithful_atEveryPrime {T : Pre0AtEveryPrime A} {d d' : X.F} (hd : d ∈ T.D) (hd' : d' ∈ T.D) (h : ∀ z, T.a d z = T.a d' z) :
    d = d' := by
  have h1 : T.act ⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d, hd⟩ = T.act ⟨CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d', hd'⟩ := by
    ext z; rw [← tower_action_eq_act_of_mem_atEveryPrime hd, ← tower_action_eq_act_of_mem_atEveryPrime hd']; exact h z
  have h2 := congrArg Subtype.val (T.faith h1)
  exact CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl_injective h2

theorem tower_action_eq_self_of_mem_fixedField_atEveryPrime {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {d : X.F} (hd : d ∈ T.D ⊓ V) (z : T.KK) (hz : z ∈ T.M V) :
    T.a d z = z := hz d hd

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

noncomputable section
variable (p : ℕ) [Fact p.Prime]

def kummerFunctionsExistAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) → ∀ (l : X.F → ℤ_[p]), IsHom p V l →
    ∀ j : ℕ, ∃ (F : T.M V) (s : T.KK), F ≠ 0 ∧ s ^ (p ^ j) = (F : T.KK) ∧
      ∀ d ∈ T.D ⊓ V, T.a d s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s

def kummerFunctionOrderAtEveryPrime : Prop := ∀ (X : CtxAtEveryPrime p) (A : ArithAtEveryPrime X) (T : Pre0AtEveryPrime A) (V : Subgroup X.F)
    [FiniteDimensional (RatFunc (Qb p)) (T.M V)], IsOpen (V : Set X.F) → ∀ (l : X.F → ℤ_[p]), IsHom p V l →
    ∀ (j : ℕ) (F : T.M V) (s : T.KK), F ≠ 0 → s ^ (p ^ j) = (F : T.KK) →
      (∀ d ∈ T.D ⊓ V, T.a d s = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s) →
      ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        PadicInt.toZModPow j ((FunctionFieldAdelesRiemannRoch.ord b F : ℤ) : ℤ_[p]) = PadicInt.toZModPow j (l ν)

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def placeStabiliserTrivialAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (O : Place (Qb p) T.KK) : Prop := ∀ d, d ∈ V → T.SendsPlaceTo d O O → d = 1

theorem generator_eq_one_iff_placeStabiliserTrivial₂_atEveryPrime {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {O : Place (Qb p) T.KK} {ν : X.F} (h : T.Gen V O ν) :
    ν = 1 ↔ placeStabiliserTrivialAtEveryPrime T V O := by
  constructor
  · rintro rfl d hd hM
    have := (h.1 d).2 ⟨hd, hM⟩
    have h2 : d ∈ (Cyc (1 : X.F) : Set X.F) := this
    rw [coe_cyc_one_eq_singleton_atEveryPrime] at h2
    exact h2
  · intro hS
    have hν : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
    obtain ⟨h1, h2⟩ := (h.1 ν).1 hν
    exact hS ν h1 h2

theorem placeStabiliserTrivial_of_moves_atEveryPrime {T : Pre0AtEveryPrime A} {V : Subgroup X.F} {O O' : Place (Qb p) T.KK} {d0 : X.F} (hd0 : d0 ∈ V)
    (hM : T.SendsPlaceTo d0 O O') (hS : placeStabiliserTrivialAtEveryPrime T V O) : placeStabiliserTrivialAtEveryPrime T V O' := by
  intro d hd hMd
  have hD0 : d0 ∈ T.D := hM.1
  have hD : d ∈ T.D := hMd.1
  have hD0i : d0⁻¹ ∈ T.D := T.D.inv_mem hD0
  have he : d0⁻¹ * d * d0 = 1 := by
    refine hS _ (V.mul_mem (V.mul_mem (V.inv_mem hd0) hd) hd0) ⟨T.D.mul_mem (T.D.mul_mem hD0i hD) hD0, fun z => ?_⟩
    rw [tower_action_mul_apply₃_atEveryPrime (T.D.mul_mem hD0i hD) hD0, tower_action_mul_apply₃_atEveryPrime hD0i hD]
    have k1 := hM.2 z
    have k2 := hMd.2 (T.a d0 z)
    have k3 := hM.2 (T.a d0⁻¹ (T.a d (T.a d0 z)))
    rw [tower_action_apply_inv_atEveryPrime hD0] at k3
    rw [k1, k2, k3]
  have : d = d0 * (d0⁻¹ * d * d0) * d0⁻¹ := by group
  rw [this, he]; group

theorem exists_moves_of_comap_eq₅_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) {T : Pre0AtEveryPrime A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {O O' : Place (Qb p) T.KK} (h : O.1.comap (algebraMap (T.M V) T.KK) = O'.1.comap (algebraMap (T.M V) T.KK)) :
    ∃ d ∈ V, T.SendsPlaceTo d O O' := by
  refine ((hGal X A T V hV).2.2.2.2.2.2.1 O O').1 fun z hz => ?_
  have := congrArg (fun S : ValuationSubring (T.M V) => (⟨z, hz⟩ : T.M V) ∈ S) h
  simpa using this

def deBAtEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) : Set (Place (Qb p) (T.M V)) :=
  {b | ∃ (O : Place (Qb p) T.KK) (ν : X.F), O.1.comap (algebraMap (T.M V) T.KK) = b.1 ∧ T.Gen V O ν ∧ ν ≠ 1}

theorem generator_ne_one_of_mem_branchPlaces₂_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) {T : Pre0AtEveryPrime A} {V : Subgroup X.F} (hV : IsOpen (V : Set X.F))
    {b : Place (Qb p) (T.M V)} (hb : b ∈ deBAtEveryPrime T V) {O : Place (Qb p) T.KK} {ν : X.F}
    (hO : O.1.comap (algebraMap (T.M V) T.KK) = b.1) (hν : T.Gen V O ν) : ν ≠ 1 := by
  obtain ⟨O', ν', hO', hν', hne⟩ := hb
  intro h1
  have hS := (generator_eq_one_iff_placeStabiliserTrivial₂_atEveryPrime hν).1 h1
  obtain ⟨d, hd, hM⟩ := exists_moves_of_comap_eq₅_atEveryPrime hGal hV (hO.trans hO'.symm)
  exact hne ((generator_eq_one_iff_placeStabiliserTrivial₂_atEveryPrime hν').2 (placeStabiliserTrivial_of_moves_atEveryPrime hd hM hS))

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

noncomputable section
open Filter Topology
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem hom_and_tendsto_logDeriv_at_point_atEveryPrime (hHy : EtaExistsUnique p) (hFld : EtaBoundByIndex p) (hEta : AbsoluteGrothendieck.GaussFieldAbelConverse.EtaFormProperties) (hPnt : Pnt_Cut_atEveryPrime p) (T : Pre0AtEveryPrime A)
    (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)] (l : X.F → ℤ_[p]) (hl : IsHom p V l)
    (f : ℕ → T.M V) (s : ℕ → T.KK) (hf : ∀ j, f j ≠ 0 ∧ s j ^ (p ^ j) = (f j : T.KK) ∧
      ∀ d ∈ T.D ⊓ V, T.a d (s j) = algebraMap (Qb p) T.KK (algClosureRootOfUnity p j) ^ (PadicInt.toZModPow j (l d)).val * s j)
    (n : ℕ) (G : GaussField₂ p n) (io : T.KK →+* G.CC) (q : G.De → X.F) (L : Subfield G.CC) (x0 : G.CC)
    (F : Polynomial G.CC) (hL : GaussFieldAbelConverse.GenOver G.FF L x0 F) (D : Fin n → G.CC → G.CC)
    (hs : ∀ s : Qb p, io (algebraMap (Qb p) T.KK s) = G.io (algebraMap (Qb p) ℂ_[p] s)) (hx : io T.x ∉ G.C')
    (hxL : io T.x ∈ L) (hD : isLogDerivations (G.ext hL) D)
    (hEv : G.HoldsOnOpenGaussSubgroup fun σ => q σ ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q σ) z)) :
    G.IsContinuousHomOnOpenSubgroup (fun σ => ![l (q σ)]) ∧ ∀ k, Tendsto (fun j => io ((dx (Qb p) (T.M V) (f j) / f j : T.M V) : T.KK) *
      D k (io T.x)) atTop (𝓝 (G.hy (fun σ => ![l (q σ)]) 0 k * G.θ k)) := by
  obtain ⟨T0, hT0, hq⟩ := hEv
  let W : Subgroup G.De :=
    { carrier := {σ | ∀ s ∈ T0, σ.1 s = s}
      mul_mem' := fun {a b} ha hb s hs => by
        show a.1 (b.1 s) = s
        rw [hb s hs, ha s hs]
      one_mem' := fun _ _ => rfl
      inv_mem' := fun {a} ha s hs => by
        show a.1.symm s = s
        conv_lhs => rw [← ha s hs]
        exact a.1.symm_apply_apply s }
  obtain ⟨-, L', x1, F', hL', -, hW⟩ := hFld.1 n G W ⟨T0, hT0, fun σ h => h⟩
  have hle : ∀ a ∈ G.FF, a ∈ L' := fun a ha => hL'.2.2.2.2 ▸ Subfield.subset_closure (Or.inl ha)
  let j : isometricAutFixing L' → G.De := fun σ => ⟨σ.1, σ.2.1, fun a ha => σ.2.2 a (hle a ha)⟩
  have hj : ∀ σ, q (j σ) ∈ T.D ⊓ V ∧ ∀ z, σ.1 (io z) = io (T.a (q (j σ)) z) := fun σ =>
    hq (j σ) ((hW (j σ)).1 σ.2.2)
  have hM : ∀ z : T.M V, io z ∈ L' := by
    intro z
    obtain ⟨y, hy, h⟩ := axLemmaBaseField_holds (G.ext hL') (io z) 0 fun σ => by
      rw [(hj σ).2, tower_action_eq_self_of_mem_fixedField_atEveryPrime (hj σ).1 _ z.2, sub_self, norm_zero]
    rw [mul_zero, norm_le_zero_iff, sub_eq_zero] at h
    exact h ▸ hy
  have hs0 : ∀ i, io (s i) ≠ 0 := fun i h => by
    have h1 : s i = 0 := (map_eq_zero io).1 h
    have h2 := (hf i).2.1
    rw [h1, zero_pow (pow_ne_zero _ (Fact.out : p.Prime).ne_zero)] at h2
    exact (hf i).1 (Subtype.ext h2.symm)
  have hact : ∀ i (σ : isometricAutFixing L'), σ.1 (io (s i)) =
      G.io (eps p i) ^ (PadicInt.toZModPow i (l (q (j σ)))).val * io (s i) := fun i σ => by
    rw [(hj σ).2, (hf i).2.2 _ (hj σ).1, map_mul, map_pow, hs, algebraMap_epsK_eq_eps]
  have hHom : GaussFieldAbelConverse.Hom L' fun σ => l (q (j σ)) := by
    refine ⟨fun σ τ => ?_, fun i => ⟨{io (s i)}, fun y hy => ?_, fun σ τ h => ?_⟩⟩
    · have : q (j (σ * τ)) = q (j σ) * q (j τ) := by
        refine tower_action_faithful_atEveryPrime (hj _).1.1 (T.D.mul_mem (hj _).1.1 (hj _).1.1) fun z => io.injective ?_
        rw [← (hj _).2, tower_action_mul_apply₃_atEveryPrime (hj _).1.1 (hj _).1.1, ← (hj σ).2, ← (hj τ).2]
        rfl
      show l _ = _
      rw [this, hl.2 _ (hj _).1.2 _ (hj _).1.2]
    · rw [Finset.mem_singleton.1 hy]
      have hp : 0 < p ^ i := pow_pos (Fact.out : p.Prime).pos _
      refine ⟨Polynomial.X ^ (p ^ i) - Polynomial.C (io (f i)), Polynomial.X_pow_sub_C_ne_zero hp _, fun m => ?_, ?_⟩
      · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow, Polynomial.coeff_C]
        refine L'.sub_mem ?_ ?_ <;> split_ifs
        exacts [L'.one_mem, L'.zero_mem, hM _, L'.zero_mem]
      · rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C, ← map_pow, (hf i).2.1,
          sub_self]
    · refine zmod_eq_of_eps_pow_val_mul_eq G i (hs0 i) ?_
      rw [← hact, ← hact]
      exact h _ (Finset.mem_singleton_self _)
  obtain ⟨⟨D', hD'⟩, h2⟩ := (hHy n 1 G).2.2 L' x1 F' hL'
  obtain ⟨hG, h3⟩ := h2 j (fun σ => ![l (q σ)]) (fun _ => rfl) fun i => by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    exact hHom
  refine ⟨hG, fun k => ?_⟩
  have hε : isCompatibleRootsOfUnity p fun n => G.io (eps p n) :=
    ⟨by show G.io _ = 1; rw [(isCompatibleRootsOfUnity_eps₄ p).1, map_one],
      fun h => (isCompatibleRootsOfUnity_eps₄ p).2.1 (G.io.injective (h.trans (map_one _).symm)),
      fun n => by show G.io _ ^ p = G.io _; rw [← map_pow, (isCompatibleRootsOfUnity_eps₄ p).2.2]⟩
  have hK : isKummerData (G.ext hL') (fun n => G.io (eps p n)) G.rt (fun i σ => G.κ i (j σ)) :=
    ⟨hε, fun i => ⟨(G.kum i).1, fun σ m => (G.kum i).2 (j σ) m⟩⟩
  have hAp : GaussFieldAbelConverse.Approx (G.ext hL') (fun n => G.io (eps p n)) (fun σ => l (q (j σ))) fun i => io (f i) := by
    choose ρ hρ using fun i => exists_isCompatiblePowRoots (p := p) (io (s i))
    have hf0 : ∀ i, io (f i) ≠ 0 := fun i h => (hf i).1 (Subtype.ext ((map_eq_zero io).1 h))
    have hr : ∀ i, isCompatiblePowRoots p (io (f i)) fun m => ρ i m ^ p ^ i := fun i =>
      ⟨by show ρ i 0 ^ _ = _; rw [(hρ i).1, ← map_pow, (hf i).2.1],
        fun m => by show (ρ i (m + 1) ^ _) ^ p = ρ i m ^ _; rw [← pow_mul, mul_comm, pow_mul, (hρ i).2]⟩
    choose κ hκ using fun i => exists_isKummerMap_of_isCompatiblePowRoots (G.ext hL') hε (hM (f i)) (hf0 i) (hr i)
    refine ⟨_, κ, fun i => ⟨hM _, hf0 i, hr i, hκ i, fun σ => zmod_eq_of_eps_pow_val_mul_eq G i (hs0 i) ?_⟩⟩
    have := hκ i σ i
    simp only [compatible_roots_pow_prime_pow_eq (hρ i).2, (hρ i).1] at this
    rw [← this]
    exact (hact i σ).symm
  have h4 := (((hEta p G.CC (G.ext hL') _ _ _ D' hK hD').1 _ hHom).2.1 _ hAp) k
  rw [h3 D' hD' 0 k]
  refine h4.congr fun i => ?_
  have hxx : io T.x ∈ L' := hM (algebraMap (RatFunc (Qb p)) (T.M V) RatFunc.X)
  have e1 : D' k (io T.x) = D k (io T.x) :=
    (((hPnt X A T).2 n G io hs hx).2 L x0 F hL D hxL hD).2.2.1 L' x1 F' hL' D' hD' k _ hxL hxx
  have e2 : D' k (io (f i)) = io (dx (Qb p) (T.M V) (f i) : T.M V) * D' k (io T.x) :=
    derivation_map_eq_map_dx_mul (k := Qb p) (io.comp (algebraMap (T.M V) T.KK)) (D' k)
      (fun a b => (hD' k).2.1 _ (hM a) _ (hM b)) (fun a b => (hD' k).2.2.1 _ (hM a) _ (hM b))
      (fun c => (hD' k).2.2.2.1 _ ((G.memIffMemRangeEmbedding _).2 ⟨_, (hs c).symm⟩)) (f i)
  show D' k (io (f i)) / io (f i) = _
  rw [e2, e1, IntermediateField.coe_div, map_div₀]
  ring

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

theorem exists_finset_coset_representatives₄_atEveryPrime (T : Pre0AtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    ∃ R : Finset X.F, (∀ r ∈ R, r ∈ T.D) ∧ ∀ d ∈ T.D, ∃ r ∈ R, d * r⁻¹ ∈ V := by
  classical
  have : Finite (X.F ⧸ V) := Subgroup.quotient_finite_of_isOpen V hV
  let _ : Fintype (X.F ⧸ V) := Fintype.ofFinite _
  let f : X.F ⧸ V → X.F := fun c =>
    if h : ∃ r ∈ T.D, (r : X.F ⧸ V) = c then (Classical.choose h)⁻¹ else 1
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · intro r hr
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.1 hr
    simp only [f]
    split_ifs with h
    · exact T.D.inv_mem (Classical.choose_spec h).1
    · exact T.D.one_mem
  · intro d hd
    have h : ∃ r ∈ T.D, (r : X.F ⧸ V) = ((d⁻¹ : X.F) : X.F ⧸ V) := ⟨d⁻¹, T.D.inv_mem hd, rfl⟩
    refine ⟨f (d⁻¹ : X.F), Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    simp only [f, dif_pos h, inv_inv]
    have h2 := (Classical.choose_spec h).2
    rw [QuotientGroup.eq] at h2
    have : d * Classical.choose h = ((Classical.choose h)⁻¹ * d⁻¹)⁻¹ := by group
    rw [this]
    exact V.inv_mem h2

theorem branchPlaces_finite_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) :
    (deBAtEveryPrime T.toPre0AtEveryPrime V).Finite := by
  classical
  obtain ⟨S, hS⟩ := T.ram
  obtain ⟨R, hR1, hR2⟩ := exists_finset_coset_representatives₄_atEveryPrime T.toPre0AtEveryPrime V hV
  let P : X.F × Place (Qb p) T.KK → Set (Place (Qb p) (T.M V)) := fun q =>
    {b | ∀ z : T.M V, z ∈ b.1 ↔ T.a q.1⁻¹ (z : T.KK) ∈ q.2.1}
  have hsub : ∀ q, (P q).Subsingleton := by
    intro q b hb b' hb'
    apply Subtype.ext
    ext z
    rw [hb z, hb' z]
  refine ((R ×ˢ S : Finset _).finite_toSet.biUnion fun q _ => (hsub q).finite).subset ?_
  rintro b ⟨O, ν, hO, hν, hne⟩
  have hν' : ν ∈ Cyc ν := Subgroup.le_topologicalClosure _ (Subgroup.mem_zpowers ν)
  obtain ⟨hνV, hM⟩ := (hν.1 ν).1 hν'
  have hD : ν ∈ T.D := hM.1
  obtain ⟨O0, hO0, e, he1, he2⟩ := hS O ⟨_, hD⟩ rfl
    (fun h => hne (CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl_injective (congrArg Subtype.val h)))
    (fun z => by rw [← tower_action_eq_act_of_mem_atEveryPrime hD]; exact hM.2 z)
  have he : (e : GroupCrossedProductAtEveryPrime A) = CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl (e : GroupCrossedProductAtEveryPrime A).left := by
    refine CrossedProductTowers.GroupCrossedProductAtEveryPrime.ext rfl ?_
    rw [he1]; rfl
  set d := (e : GroupCrossedProductAtEveryPrime A).left
  have hdD : d ∈ T.D := by
    show CrossedProductTowers.GroupCrossedProductAtEveryPrime.inl d ∈ T.E
    rw [← he]; exact e.2
  have hact : ∀ z, T.act e z = T.a d z := by
    intro z; rw [tower_action_eq_act_of_mem_atEveryPrime hdD]; congr 2; exact Subtype.ext he
  obtain ⟨r, hr, hrV⟩ := hR2 d hdD
  have hrD := hR1 r hr
  refine Set.mem_biUnion (x := (r, O0)) (Finset.mem_coe.2 (Finset.mem_product.2 ⟨hr, hO0⟩)) ?_
  intro z
  have hvD : d * r⁻¹ ∈ T.D := T.D.mul_mem hdD (T.D.inv_mem hrD)
  have h1 : T.a (d * r⁻¹)⁻¹ (z : T.KK) = z := tower_action_eq_self_of_mem_fixedField_atEveryPrime ⟨T.D.inv_mem hvD, V.inv_mem hrV⟩ _ z.2
  have h2 : (d⁻¹ : X.F) = r⁻¹ * (d * r⁻¹)⁻¹ := by group
  have h3 : T.a d⁻¹ (z : T.KK) = T.a r⁻¹ (z : T.KK) := by
    rw [h2, tower_action_mul_apply₃_atEveryPrime (T.D.inv_mem hrD) (T.D.inv_mem hvD), h1]
  have h4 := he2 (T.a d⁻¹ (z : T.KK))
  rw [hact, tower_action_apply_inv_atEveryPrime hdD] at h4
  rw [← h3, h4, ← hO]
  rfl

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE

end

section

namespace AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.GaussFields.HyodoTheorem AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.CrossedProductExtension.L0 AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers

noncomputable section
variable {p : ℕ} [Fact p.Prime] {X : CtxAtEveryPrime p} {A : ArithAtEveryPrime X}

def negBranchDivisor₆AtEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) : FunctionFieldAdelesRiemannRoch.Dv (Qb p) (T.M V) :=
  ∑ b ∈ (branchPlaces_finite_atEveryPrime T V hV).toFinset, Finsupp.single b (-1)

open Classical in
theorem negBranchDivisor_apply₅_atEveryPrime (T : PreAtEveryPrime A) (V : Subgroup X.F) (hV : IsOpen (V : Set X.F)) (b : Place (Qb p) (T.M V)) :
    negBranchDivisor₆AtEveryPrime T V hV b = if b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V then -1 else 0 := by
  unfold negBranchDivisor₆AtEveryPrime
  rw [Finsupp.finsetSum_apply]
  simp only [Finsupp.single_apply]
  rw [Finset.sum_ite_eq' (branchPlaces_finite_atEveryPrime T V hV).toFinset b (fun _ => (-1 : ℤ))]
  simp

theorem ord_bound_iff_mem_negBranchDivisor_space_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : PreAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) (z : T.M V) :
    (∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z)) ↔ z ∈ FunctionFieldAdelesRiemannRoch.WW (negBranchDivisor₆AtEveryPrime T V hV) := by
  classical
  constructor
  · intro h
    by_cases hz : z = 0
    · exact Or.inl hz
    refine Or.inr fun b => ?_
    obtain ⟨O, hO⟩ := exists_place_over_fixedField_place₄_atEveryPrime T V b
    obtain ⟨ν, hν, -⟩ := ((hGal X A T.toPre0AtEveryPrime V hV).2.2.2.2.2.1 O).2
    rw [negBranchDivisor_apply₅_atEveryPrime]
    by_cases hb : b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V
    · rw [if_pos hb]; exact (h b O ν hO hν).1
    · rw [if_neg hb]
      refine (h b O ν hO hν).2 ?_
      by_contra hne
      exact hb ⟨O, ν, hO, hν, hne⟩
  · intro h b O ν hO hν
    rcases h with h | h
    · subst h; simp [FunctionFieldAdelesRiemannRoch.ordw_zero_eq_zero]
    have h1 := h b
    rw [negBranchDivisor_apply₅_atEveryPrime] at h1
    by_cases hb : b ∈ deBAtEveryPrime T.toPre0AtEveryPrime V
    · rw [if_pos hb] at h1
      exact ⟨h1, fun h1' => absurd h1' (generator_ne_one_of_mem_branchPlaces₂_atEveryPrime hGal hV hb hO hν)⟩
    · rw [if_neg hb] at h1
      exact ⟨by omega, fun _ => h1⟩

set_option maxSynthPendingDepth 3 in
set_option synthInstance.maxSize 512 in
set_option maxHeartbeats 800000 in
set_option synthInstance.maxHeartbeats 200000 in
theorem exists_basis_log_pole_forms_atEveryPrime (hGal : GaloisTheoryStatementAtEveryPrime p) (T : PreAtEveryPrime A) (V : Subgroup X.F) [FiniteDimensional (RatFunc (Qb p)) (T.M V)]
    (hV : IsOpen (V : Set X.F)) :
    ∃ (m : ℕ) (g : Fin m → T.M V), LinearIndependent (Qb p) g ∧ ∀ z : T.M V,
      z ∈ Submodule.span (Qb p) (Set.range g) ↔ ∀ (b : Place (Qb p) (T.M V)) (O : Place (Qb p) T.KK) (ν : X.F),
        O.1.comap (algebraMap (T.M V) T.KK) = b.1 → T.Gen V O ν →
        -1 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z ∧ (ν = 1 → 0 ≤ FunctionFieldAdelesRiemannRoch.formOrder₂ b z) := by
  set D := negBranchDivisor₆AtEveryPrime T V hV
  set W := Submodule.span (Qb p) (FunctionFieldAdelesRiemannRoch.WW D)
  have hfin : FiniteDimensional (Qb p) W := ((FunctionFieldAdelesRiemannRoch.riemannRochTheorem_holds (Qb p) (T.M V)) D).2.1
  have hset : (W : Set (T.M V)) = FunctionFieldAdelesRiemannRoch.WW D := ((FunctionFieldAdelesRiemannRoch.w63_Ord (Qb p) (T.M V)).2.2 D).2
  let b := Module.finBasis (Qb p) W
  refine ⟨Module.finrank (Qb p) W, fun i => (b i : T.M V), ?_, fun z => ?_⟩
  · exact b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  · have hspan : Submodule.span (Qb p) (Set.range fun i => (b i : T.M V)) = W := by
      have : (Set.range fun i => (b i : T.M V)) = W.subtype '' Set.range b := by
        rw [← Set.range_comp]; rfl
      rw [this, Submodule.span_image, b.span_eq, Submodule.map_top, Submodule.range_subtype]
    rw [hspan, ord_bound_iff_mem_negBranchDivisor_space_atEveryPrime hGal T V hV z, ← hset]
    rfl

end

end AbsoluteGrothendieck.CrossedProductExtension.CrossedProductTowers.DE

end
