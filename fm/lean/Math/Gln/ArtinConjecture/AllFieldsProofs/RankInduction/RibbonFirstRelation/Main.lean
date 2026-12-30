import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonFirstRelation.Jets
import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.RibbonFirstRelation.Twist
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.RibbonJetWeight
open ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.Gal ArtinSoluble IsLocalRing Filter Ideal.Quotient

section marks
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : ArtinAllFields.Fld E}

theorem homs_zero {R : Type} [CommRing R] {S : F.Lev} {ξ : F.G → R} (h : ξ ∈ S.homs R) : ξ 1 = 0 := by
  have e := h.1 1 1
  rw [one_mul] at e
  simpa using e

theorem homs_inv {R : Type} [CommRing R] {S : F.Lev} {ξ : F.G → R} (h : ξ ∈ S.homs R) (g : F.G) : ξ g⁻¹ = -ξ g := by
  have e := h.1 g g⁻¹
  rw [mul_inv_cancel, homs_zero h] at e
  linear_combination -e

theorem homs_is {R : Type} [CommRing R] {S : F.Lev} {ξ : F.G → R} (h : ξ ∈ S.homs R) {μ : Mark F} {g : F.G}
    (hμ : μ.IsConjugateAtLevel S g) : ξ μ.el = ξ g := by
  obtain ⟨x, hx⟩ := hμ
  have hk : g⁻¹ * (x * μ.el * x⁻¹) ∈ clKer F.G S.set := (QuotientGroup.eq_one_iff _).mp (ArtinAllFields.EisensteinLadder.toCl_pKer hx)
  have h0 := h.2 _ hk
  rw [h.1, h.1, h.1, homs_inv h, homs_inv h] at h0
  linear_combination h0

theorem mark_element_mem_decomposition (μ : Mark F) : μ.el ∈ Dec μ.prime := by
  rcases μ with ⟨v, a, b⟩ | ⟨v, g⟩
  · exact Subgroup.mul_mem _ (Subgroup.pow_mem _ (frob_mem _) _) (Subgroup.pow_mem _ (tau_mem v.2) _)
  · exact g.2
end marks

section ring
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

omit [IsScal p O] in
theorem uT_map_algHom_id {n : ℕ} : (uT O D.K n).map (AlgHom.id O (𝕋 O D.K n)) = uT O D.K n := rfl

theorem heckeSwap_mark_trace_of_ok {n : ℕ} {μ : Mark D.K} (ok : μ.Ok D) : swapParameters O D n (μ.tr (uT O D.K n)) = μ.tr (uT O D.K n) := by
  rw [Summands₂.map_tr]
  have hm : (uT O D.K n).map (swapParameters O D n) = { uT O D.K n with toPar := (uT O D.K n).toPar.swap D } := by
    apply Dat.map_hom
    intro a
    rcases a with (_ | ⟨v, g, i⟩) | ⟨v, i⟩ | ⟨v, i⟩
    · exact Ser.X_mem _
    · show (1 + Ser.X O _) - 1 ∈ _
      simpa using Ser.X_mem _
    · exact Ser.X_mem _
    · exact Ser.X_mem _
  rw [hm]
  rcases μ with ⟨v, a, b⟩ | ⟨v, g⟩
  · simp [Mark.tr, Dat.Q]
  · simp [Mark.tr, Par.swap, ok.1]

theorem rel₁_le_empty {n : ℕ} {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) :
    rel₁ O D n S ≤ hecke (Cond.locus {} 𝔶 S) := by
  have hAt : ({} : Cond D.K).At 𝔶 := U.at_of_std (b := n + 1) ⟨fun _ i hi => by simp [RankInduction₂.blk]; omega, fun _ h => h.elim⟩
  refine le_trans ?_ (Ideal.comap_mono (U.nice hAt).ge)
  refine le_trans ?_ (Ideal.comap_mono (blockTriangularIdeal_le_all (n := n) (S := S) (b := 0) {}))
  exact le_trans (le_trans le_sup_right le_sup_left) (rels_le (b := 0))

theorem blk_at {n b : ℕ} {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K n)} (U : IsUnobstructed₃ 𝔶 S) : (blk D b).At 𝔶 :=
  U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ h => h.elim⟩

theorem tied_at {k b : ℕ} (hb : b + 2 * D.b ≤ k) {S : D.K.Lev} {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (U : IsUnobstructed₃ 𝔶 S) :
    (tied₀ D b k).At 𝔶 :=
  U.at_of_std (b := b) ⟨fun _ _ _ => rfl, fun _ h => ⟨h, ⟨k, by ring⟩, fun h => h, Or.inl (by omega)⟩⟩

end ring

section jets
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

omit [IsScal p O] in
theorem prod_bot_le {n : ℕ} (C : Cut n) (X : Ideal (𝕋 O D.K C.k)) (Y : Ideal (𝕋 O D.K C.k')) :
    C.prod (O := O) (F := D.K) ⊥ ⊥ ≤ C.prod X Y := by
  unfold Cut.prod
  simp only [Ideal.map_bot, bot_sup_eq]
  exact le_sup_right

theorem jet_prod {n m : ℕ} (C : Cut n) (X : ℕ → Ideal (𝕋 O D.K C.k)) (Y : Ideal (𝕋 O D.K C.k')) (lam nu : Mark D.K)
    {u a : 𝕋 O D.K C.k} (hj : u * (lam.tr (uT O D.K C.k) - nu.tr (uT O D.K C.k)) - (uT O D.K C.k).w ^ m * a ∈ X (m + 1))
    (hY : lam.tr (uT O D.K C.k') - nu.tr (uT O D.K C.k') ∈ Y) :
    Jet (C.in₀ O _ (uT O D.K n).w) (fun m => C.prod (X m) Y) m
      (C.in₀ O _ (lam.tr (uT O D.K n) - nu.tr (uT O D.K n))) (C.in₁ O _ a) (C.in₁ O _ u) := by
  unfold Jet
  set P := C.prod (X (m + 1)) Y with hP
  rw [← Ideal.Quotient.eq_zero_iff_mem]
  have hX : Ideal.map (C.in₁ O D.K) (X (m + 1)) ≤ P := le_sup_left.trans le_sup_left
  have hYm : Ideal.map (C.in₂ O D.K) Y ≤ P := le_sup_right.trans le_sup_left
  have hE : Ideal.span {r | C.Eqn ((uT O D.K n).map (C.in₀ O D.K)) ((uT O D.K C.k).map (C.in₁ O D.K))
      ((uT O D.K C.k').map (C.in₂ O D.K)) r} ≤ P := le_sup_right
  have tl := prod_bot_le C (X (m + 1)) Y (Cut.tr_add C lam)
  have tn := prod_bot_le C (X (m + 1)) Y (Cut.tr_add C nu)
  have q1 := Ideal.Quotient.eq_zero_iff_mem.2 tl
  have q2 := Ideal.Quotient.eq_zero_iff_mem.2 tn
  rw [← hP] at q1 q2
  have q3 := Ideal.Quotient.eq_zero_iff_mem.2 (hX (Ideal.mem_map_of_mem _ hj))
  have q4 := Ideal.Quotient.eq_zero_iff_mem.2 (hYm (Ideal.mem_map_of_mem _ hY))
  have q5 : Ideal.Quotient.mk P (C.in₀ O D.K (uT O D.K n).w - C.in₁ O D.K (uT O D.K C.k).w) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.2 (hE (Ideal.subset_span Cut.Eqn.w))
  simp only [map_sub, map_mul, map_pow] at q1 q2 q3 q4 q5 ⊢
  have q5' : Ideal.Quotient.mk P (C.in₀ O D.K (uT O D.K n).w) = Ideal.Quotient.mk P (C.in₁ O D.K (uT O D.K C.k).w) :=
    sub_eq_zero.1 q5
  rw [q5']
  linear_combination (Ideal.Quotient.mk P (C.in₁ O D.K u)) * (q1 - q2 + q4) + q3
end jets

section quot
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p}

omit [Fact p.Prime] in
theorem alg_inj {B : Type} [CommRing B] [IsDomain B] [Algebra O B] (hp : (p : B) ≠ 0) :
    Function.Injective (algebraMap O B) := by
  rw [injective_iff_map_eq_zero]
  intro a ha
  by_contra hne
  have hP : (RingHom.ker (algebraMap O B)).IsPrime := RingHom.ker_isPrime _
  have hne' : RingHom.ker (algebraMap O B) ≠ ⊥ := by
    intro h
    have : a ∈ RingHom.ker (algebraMap O B) := ha
    rw [h, Ideal.mem_bot] at this
    exact hne this
  have hmax : RingHom.ker (algebraMap O B) = maximalIdeal O := IsLocalRing.eq_maximalIdeal (hP.isMaximal hne')
  have hpk : (p : O) ∈ RingHom.ker (algebraMap O B) := hmax ▸ IsScal.p_mem
  rw [RingHom.mem_ker, map_natCast] at hpk
  exact hp hpk

theorem quot_local {n : ℕ} {z : Ideal (𝒰 O D.K n)} (hz : z ≠ ⊤) : IsLocalHom (algebraMap O (𝒰 O D.K n ⧸ z)) := by
  have l1 := Summands₂.mk_local hz
  have l2 : IsLocalHom (algebraMap O (𝒰 O D.K n)) := AnalyticLocalRing.loc
  refine ⟨fun a h => l2.map_nonunit a (l1.map_nonunit _ ?_)⟩
  rwa [Ideal.Quotient.mkₐ_eq_mk, ← Ideal.Quotient.algebraMap_eq, ← IsScalarTower.algebraMap_apply]

omit [IsScal p O] in
theorem quot_p {n : ℕ} {z : Ideal (𝒰 O D.K n)} (hp : (p : 𝒰 O D.K n) ∉ z) : (p : 𝒰 O D.K n ⧸ z) ≠ 0 := by
  rw [← map_natCast (Ideal.Quotient.mk z), Ne, Ideal.Quotient.eq_zero_iff_mem]
  exact hp
end quot

section moved
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

def IsSwapStableAtLevel (𝔜 : Chain O A) (I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)) (a k b : ℕ) (S : D.K.Lev) : Prop :=
  ∀ m, ∀ r ∈ I a (k + k + 1) b S m, swapParameters O D _ r ∈ I a _ (k + 1 + b) S m →
    ∀ α β : ∀ s, (Cut.half k s).𝕋₃ O D.K, (∀ s, let C := Cut.half k s
      Jet (C.in₀ O _ (uT O _ _).w) (fun m => C.prod (I (a + C.c) k b S m) (hecke (Cond.locus {} (𝔜.pt (a + C.c') k) S))) m
        (C.in₀ O _ (bif s then r else swapParameters O D _ r)) (α s) (β s)) →
      Cut.data₃ O _ _ (α true) * Cut.data₃ O _ _ (β false) - Cut.data₃ O _ _ (α false) * Cut.data₃ O _ _ (β true) ∈
        (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) S

def TM {k : ℕ} (𝔶 : Ideal (𝒰 O D.K (k + k + 1))) (b : ℕ) (X : Finset D.K.Prime) (S : D.K.Lev) : Prop :=
  ∀ z, z = (tied₀ D b k).locus 𝔶 S →
    ∀ d₁ ∈ Tan ((Ideal.Quotient.mkₐ O z).comp (subMap O _ _ 0 k)) (RankInduction₂.summand z 0 k),
      (∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d₁ (((uS O _ k).c v g).y i l) = 0) →
    ∃ u ≠ 0, ∃ d ∈ Tan (Ideal.Quotient.mkₐ O z) z, ∃ ψ ∈ S.homs (_ ⧸ z),
      (∀ v, Wild v ∨ v ∈ X → ∀ g ∈ Dec v, ψ g = 0) ∧ (∀ r, d (subMap O _ _ 0 k r) = u * d₁ r) ∧
      (uS O D.K k).map (d ∘ subMap O _ _ (k + 1) k) =
        ((uS O D.K k).map (Ideal.Quotient.mkₐ O z ∘ subMap O _ _ (k + 1) k)).tw ψ

example (𝔜 : Chain O A) (I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)) (H : LadderSegmentFamilies 𝔜 I) {a k b : ℕ}
    (h : IsSeg D a k b) : ∀ᶠ S in high A, IsSwapStableAtLevel 𝔜 I a k b S := H.swap_jet h

example {k b : ℕ} {𝔶 : Ideal (𝒰 O D.K (k + k + 1))} (y : IsBase A 𝔶) (h : b + 2 * D.b ≤ k) (X : Finset D.K.Prime) :
    ∀ᶠ S in far A, TM 𝔶 b X S := y.tied_move h X
end moved

section moved2
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls}

theorem moved (𝔜 : Chain O A) (I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)) {a k b m : ℕ} (h : IsSeg D a k b)
    {T : D.K.Lev}
    (fA : IsFamily (I a k b T) (𝔜.pt a k) b T) (fB : IsFamily (I (a + (k + 1)) k b T) (𝔜.pt (a + (k + 1)) k) b T)
    (ihA : rel₁ O D k T ≤ I a k b T m) (ihB : rel₁ O D k T ≤ I (a + (k + 1)) k b T m)
    (ihD : rel₁ O D (k + k + 1) T ≤ I a (k + k + 1) b T m)
    (ihD' : rel₁ O D (k + k + 1) T ≤ I a (k + k + 1) (k + 1 + b) T m)
    (sj : IsSwapStableAtLevel 𝔜 I a k b T)
    (UA : IsUnobstructed₃ (𝔜.pt a k) T) (UB : IsUnobstructed₃ (𝔜.pt (a + (k + 1)) k) T) (UD : IsUnobstructed₃ (𝔜.pt a (k + k + 1)) T)
    (ts : ∀ c ∈ [0, k + 1], RankInduction₂.summand ((tied₀ D b k).locus (𝔜.pt a (k + k + 1)) T) c k = (blk D b).locus (𝔜.pt (a + c) k) T)
    {lam nu : Mark D.K} (olam : lam.Ok D) (onu : nu.Ok D) (hln : lam.IsConjugateAtLevel T nu.el)
    {ψ₁ : D.K.G → O} {u₁ : O} (u₁0 : u₁ ≠ 0) (hψ₁ : ψ₁ nu.el = u₁) (vψ₁ : ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ψ₁ g = 0)
    (mψ₁ : ψ₁ ∈ T.homs O) (tm : TM (𝔜.pt a (k + k + 1)) b {nu.prime} T) :
    lam.tr (uT O D.K k) - nu.tr (uT O D.K k) ∈ I a k b T (m + 1) := by
  have hb : b + 2 * D.b ≤ k := h.le
  set r := lam.tr (uT O D.K k) - nu.tr (uT O D.K k) with hr
  set r₂ := lam.tr (uT O D.K (k + k + 1)) - nu.tr (uT O D.K (k + k + 1)) with hr₂
  have hr1 : r ∈ rel₁ O D k T := Ideal.subset_span ⟨lam, nu, olam, onu, hln, rfl⟩
  have hr2 : r₂ ∈ rel₁ O D (k + k + 1) T := Ideal.subset_span ⟨lam, nu, olam, onu, hln, rfl⟩
  have hsw : swapParameters O D _ r₂ = r₂ := by rw [hr₂, map_sub, heckeSwap_mark_trace_of_ok olam, heckeSwap_mark_trace_of_ok onu]
  obtain ⟨uA, huA, aA, hjA⟩ := exists_jet fA.toIsRibbon m r (ihA hr1)
  obtain ⟨uB, huB, aB, hjB⟩ := exists_jet fB.toIsRibbon m r (ihB hr1)
  have eA : r ∈ hecke (Cond.locus {} (𝔜.pt a k) T) := rel₁_le_empty UA hr1
  have eB : r ∈ hecke (Cond.locus {} (𝔜.pt (a + (k + 1)) k) T) := rel₁_le_empty UB hr1
  have key := sj m r₂ (ihD hr2) (by rw [hsw]; exact ihD' hr2)
    (fun s => (Cut.half k s).in₁ O D.K (bif s then aA else aB)) (fun s => (Cut.half k s).in₁ O D.K (bif s then uA else uB))
    (by
      intro s
      cases s
      · simp only [cond_false]
        rw [hsw]
        exact jet_prod (Cut.half k false) _ _ lam nu hjB eA
      · simp only [cond_true]
        exact jet_prod (Cut.half k true) _ _ lam nu hjA eB)
  set z := (tied₀ D b k).locus (𝔜.pt a (k + k + 1)) T with hz
  have d3 : ∀ (s : Bool) (x : 𝕋 O D.K k), Cut.data₃ O D.K (Cut.half k s) (Cut.in₁ O D.K (Cut.half k s) x) =
      subMap O D.K (k + k + 1) (Cut.half k s).c k (data O D.K k x) := fun s x => by
    have := congrArg (fun f => f x) (Cut.data₃_comp (Cut.half k s)).2.1
    simpa using this
  simp only [cond_true, cond_false, d3] at key
  change subMap O D.K (k + k + 1) 0 k (data O D.K k aA) * subMap O D.K (k + k + 1) (k + 1) k (data O D.K k uB) -
    subMap O D.K (k + k + 1) (k + 1) k (data O D.K k aB) * subMap O D.K (k + k + 1) 0 k (data O D.K k uA) ∈ z at key
  have ts0 : RankInduction₂.summand z 0 k = (blk D b).locus (𝔜.pt a k) T := by simpa using ts 0 (by simp)
  have ts1 : RankInduction₂.summand z (k + 1) k = (blk D b).locus (𝔜.pt (a + (k + 1)) k) T := ts (k + 1) (by simp)
  have hAt := tied_at hb UD
  have N := UD.nice hAt
  have : z.IsPrime := N.prime
  have hzt : z ≠ ⊤ := N.prime.ne_top
  have hpz : (p : 𝒰 O D.K (k + k + 1)) ∉ z := fun hp => (UD.p_mem hAt).1 hp
  have : CA.IsCNL (𝒰 O D.K (k + k + 1) ⧸ z) := UD.isCompleteNoetherianLocal_locus hAt
  have : IsLocalHom (algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z)) := quot_local hzt
  have : AnalyticLocalRing O (𝒰 O D.K (k + k + 1) ⧸ z) := AnalyticLocalRing.of_isCNL (O := O)
  have hinj := alg_inj (O := O) (B := 𝒰 O D.K (k + k + 1) ⧸ z) (quot_p hpz)
  have : CharZero (𝒰 O D.K (k + k + 1) ⧸ z) := charZero_of_injective_algebraMap hinj
  obtain ⟨T₁, hT₁, eT₁⟩ := exists_tangent_map_eq_twist (O := O) (F := D.K) (n := k) (algebraMap O _ ∘ ψ₁)
  have pres₁ : ∀ m' x, x ∈ I a k b T m' → T₁ x ∈ I a k b T m' := fun m' x hx => fA.twist ψ₁ mψ₁ vψ₁ T₁ hT₁ eT₁ m' x hx
  have hw₁ : T₁ (uT O D.K k).w = 0 := congrArg (·.w) eT₁
  have add₁ : ∀ g g' : D.K.G, (algebraMap O (𝕋 O D.K k) ∘ ψ₁) (g * g') =
      (algebraMap O (𝕋 O D.K k) ∘ ψ₁) g + (algebraMap O (𝕋 O D.K k) ∘ ψ₁) g' := fun g g' => by
    simp [mψ₁.1 g g']
  have wt₁ : ∀ μ : Mark D.K, T₁ (μ.tr (uT O D.K k)) = algebraMap O _ (ψ₁ μ.el) * μ.tr (uT O D.K k) := fun μ => by
    simpa using Mark.tr_tw hT₁ (by rw [uT_map_algHom_id]; exact eT₁) μ add₁
  have ψl : ψ₁ lam.el = u₁ := (homs_is mψ₁ hln).trans hψ₁
  have hTr : T₁ r = algebraMap O _ u₁ * r := by rw [hr, map_sub, wt₁, wt₁, ψl, hψ₁]; ring
  have WA := weight fA.toIsRibbon hT₁ pres₁ hw₁ (algebraMap O _ u₁) hTr hjA
  obtain ⟨D₁, hD₁, eD₁, -, -, hloc⟩ := exists_twist (O := O) (D := D) (n := k) (S := T) mψ₁
  have hblk : ∀ x ∈ (blk D b).locus (𝔜.pt a k) T, D₁ x ∈ (blk D b).locus (𝔜.pt a k) T := by
    refine (hloc (blk D b) fun v i _ hw g hg _ => ?_).2 _ UA (blk_at UA)
    have hv : v ∈ DistinguishedWildPrimes D := by
      by_contra hv
      exact hw (by simp [RankInduction₂.blk, hv])
    exact vψ₁ v hv g hg
  let d₁ : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ z :=
    (Ideal.Quotient.mkₐ O z).toLinearMap ∘ₗ ((subMap O D.K (k + k + 1) 0 k).toLinearMap ∘ₗ D₁)
  have hd₁ : d₁ ∈ Tan ((Ideal.Quotient.mkₐ O z).comp (subMap O D.K (k + k + 1) 0 k)) (RankInduction₂.summand z 0 k) := by
    refine ⟨fun x y => ?_, fun x hx => ?_⟩
    · simp only [d₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply, AlgHom.comp_apply, hD₁.1 x y, AlgHom.id_apply,
        map_add, map_mul]
    · have hx' : x ∈ (blk D b).locus (𝔜.pt a k) T := ts0 ▸ hx
      have := hblk x hx'
      rw [← ts0] at this
      simp only [d₁, LinearMap.comp_apply, AlgHom.toLinearMap_apply]
      rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
      exact this
  have hvert : ∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d₁ (((uS O D.K k).c v g).y i l) = 0 := by
    intro v hv g i l
    have h0 : D₁ (((uS O D.K k).c v g).y i l) = 0 := by
      have := congrArg (fun P : Sol D.K k (𝒰 O D.K k) => (P.c v g).y i l) eD₁
      simp only [Sol.tw, scalarTwistElement] at this
      rw [show ((Sol.map (⇑D₁) (uS O D.K k)).c v g).y i l = D₁ (((uS O D.K k).c v g).y i l) from rfl] at this
      rw [this]
      simp [vψ₁ v hv g g.2]
    simp [d₁, h0]
  obtain ⟨u, hu0, d, hd, ψ, hψ, hψ0, hdA, hdB⟩ := tm z rfl d₁ hd₁ hvert
  have linkA : ∀ x, D₁ (data O D.K k x) = data O D.K k (T₁ x) := fun x => by
    have := comb (AlgHom.id O (𝒰 O D.K k)) hD₁ (ψ := algebraMap O _ ∘ ψ₁) eD₁ (Finset.univ : Finset Unit)
      (fun _ => 1) (fun _ => ψ₁) (fun _ => T₁) (fun _ => hT₁) (fun _ => eT₁) (by simp) x
    simpa using this
  have dA : ∀ x, d (subMap O D.K (k + k + 1) 0 k (data O D.K k x)) =
      u * Ideal.Quotient.mkₐ O z (subMap O D.K (k + k + 1) 0 k (data O D.K k (T₁ x))) := fun x => by
    rw [hdA]
    simp [d₁, linkA]
  have hspan := homs_span (O := O) (B := 𝒰 O D.K (k + k + 1) ⧸ z) (S := T) hψ
  obtain ⟨N', c, g, hg⟩ := Submodule.mem_span_set'.1 hspan
  have hgi : ∀ i, ∃ ξ : D.K.G → O, (ξ ∈ T.homs O ∧ ∀ x, ψ x = 0 → ξ x = 0) ∧
      (⇑(algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z)) ∘ ξ) = (g i : D.K.G → 𝒰 O D.K (k + k + 1) ⧸ z) := fun i => (g i).2
  choose ξ hξ hξe using hgi
  choose Tt hTt eTt using fun i => exists_tangent_map_eq_twist (O := O) (F := D.K) (n := k) (algebraMap O _ ∘ ξ i)
  let δ : 𝒰 O D.K k →ₗ[O] 𝒰 O D.K (k + k + 1) ⧸ z := d ∘ₗ (subMap O D.K (k + k + 1) (k + 1) k).toLinearMap
  have hδ : δ ∈ Tan ((Ideal.Quotient.mkₐ O z).comp (subMap O D.K (k + k + 1) (k + 1) k)) ∅ :=
    ⟨fun x y => by simp [δ, hd.1], fun x h => h.elim⟩
  have l1 := Summands₂.mk_local hzt
  have : IsLocalHom (((Ideal.Quotient.mkₐ O z).comp (subMap O D.K (k + k + 1) (k + 1) k)).comp (data O D.K k)) :=
    ⟨fun x hx => (Ser.isLocalHom_ser ((subMap O D.K (k + k + 1) (k + 1) k).comp (data O D.K k))).map_nonunit x
      (l1.map_nonunit _ hx)⟩
  have hsum : ψ = ∑ i ∈ Finset.univ, c i • (⇑(algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z)) ∘ ξ i) := by
    rw [← hg]
    simp [hξe]
  have linkB := comb ((Ideal.Quotient.mkₐ O z).comp (subMap O D.K (k + k + 1) (k + 1) k)) hδ hdB Finset.univ c ξ Tt hTt
    eTt hsum
  have WB : ∀ i, aB * Tt i uB + 0 * uB * aB - uB * Tt i aB ∈ hecke ((blk D b).locus (𝔜.pt (a + (k + 1)) k) T) := by
    intro i
    have v0 : ∀ v ∈ DistinguishedWildPrimes D, ∀ g ∈ Dec v.1, ξ i g = 0 := fun v _ g hg => (hξ i).2 g (hψ0 v.1 (Or.inl v.2) g hg)
    have pres : ∀ m' x, x ∈ I (a + (k + 1)) k b T m' → Tt i x ∈ I (a + (k + 1)) k b T m' :=
      fun m' x hx => fB.twist (ξ i) (hξ i).1 v0 (Tt i) (hTt i) (eTt i) m' x hx
    have hw : Tt i (uT O D.K k).w = 0 := congrArg (·.w) (eTt i)
    have addi : ∀ g g' : D.K.G, (algebraMap O (𝕋 O D.K k) ∘ ξ i) (g * g') =
        (algebraMap O (𝕋 O D.K k) ∘ ξ i) g + (algebraMap O (𝕋 O D.K k) ∘ ξ i) g' := fun g g' => by
      simp [(hξ i).1.1 g g']
    have wti : ∀ μ : Mark D.K, Tt i (μ.tr (uT O D.K k)) = algebraMap O _ (ξ i μ.el) * μ.tr (uT O D.K k) := fun μ => by
      simpa using Mark.tr_tw (hTt i) (by rw [uT_map_algHom_id]; exact eTt i) μ addi
    have n0 : ξ i nu.el = 0 := (hξ i).2 _ (hψ0 nu.prime (Or.inr (Finset.mem_singleton_self _)) nu.el (mark_element_mem_decomposition nu))
    have l0 : ξ i lam.el = 0 := (homs_is (hξ i).1 hln).trans n0
    have hTr' : Tt i r = 0 * r := by rw [hr, map_sub, wti, wti, n0, l0]; simp
    exact weight fB.toIsRibbon (hTt i) pres hw 0 hTr' hjB
  let φA : 𝕋 O D.K k →ₐ[O] 𝒰 O D.K (k + k + 1) ⧸ z := (Ideal.Quotient.mkₐ O z).comp ((subMap O D.K (k + k + 1) 0 k).comp (data O D.K k))
  let φB : 𝕋 O D.K k →ₐ[O] 𝒰 O D.K (k + k + 1) ⧸ z := (Ideal.Quotient.mkₐ O z).comp ((subMap O D.K (k + k + 1) (k + 1) k).comp (data O D.K k))
  have zA : ∀ x, x ∈ hecke ((blk D b).locus (𝔜.pt a k) T) → φA x = 0 := fun x hx => by
    simp only [φA, AlgHom.comp_apply]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    have : data O D.K k x ∈ RankInduction₂.summand z 0 k := ts0 ▸ hx
    exact this
  have zB : ∀ x, x ∈ hecke ((blk D b).locus (𝔜.pt (a + (k + 1)) k) T) → φB x = 0 := fun x hx => by
    simp only [φB, AlgHom.comp_apply]
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    have : data O D.K k x ∈ RankInduction₂.summand z (k + 1) k := ts1 ▸ hx
    exact this
  have nzA : ∀ x, φA x = 0 → x ∈ hecke ((blk D b).locus (𝔜.pt a k) T) := fun x hx => by
    simp only [φA, AlgHom.comp_apply] at hx
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    have : data O D.K k x ∈ RankInduction₂.summand z 0 k := hx
    exact ts0 ▸ this
  have nzB : ∀ x, φB x = 0 → x ∈ hecke ((blk D b).locus (𝔜.pt (a + (k + 1)) k) T) := fun x hx => by
    simp only [φB, AlgHom.comp_apply] at hx
    rw [Ideal.Quotient.mkₐ_eq_mk, Ideal.Quotient.eq_zero_iff_mem] at hx
    have : data O D.K k x ∈ RankInduction₂.summand z (k + 1) k := hx
    exact ts1 ▸ this
  have eK : φA aA * φB uB - φB aB * φA uA = 0 := by
    have := (Ideal.Quotient.eq_zero_iff_mem (I := z)).2 key
    simpa [φA, φB, Ideal.Quotient.mkₐ_eq_mk] using this
  have eWA : φA aA * φA (T₁ uA) + algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z) u₁ * φA uA * φA aA - φA uA * φA (T₁ aA) = 0 := by
    have := zA _ WA
    simpa [map_sub, map_mul, map_add] using this
  have eWB : ∀ i, φB aB * φB (Tt i uB) - φB uB * φB (Tt i aB) = 0 := fun i => by
    have := zB _ (WB i)
    simpa [map_sub, map_mul, map_add] using this
  have edA : ∀ x, d (subMap O D.K (k + k + 1) 0 k (data O D.K k x)) = u * φA (T₁ x) := fun x => by
    rw [dA]; rfl
  have edB : ∀ x, d (subMap O D.K (k + k + 1) (k + 1) k (data O D.K k x)) = ∑ i, c i * φB (Tt i x) := fun x => by
    have := linkB x
    simpa [δ, φB] using this
  have edK := hd.2 _ key
  rw [map_sub, hd.1, hd.1, edA, edA, edB, edB] at edK
  set su := ∑ i, c i * φB (Tt i uB)
  set sa := ∑ i, c i * φB (Tt i aB)
  have eWBs : φB uB * sa - φB aB * su = 0 := by
    simp only [su, sa, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun i _ => ?_
    linear_combination (-(c i)) * eWB i
  have edK' : φA aA * su + φB uB * (u * φA (T₁ aA)) - (φB aB * (u * φA (T₁ uA)) + φA uA * sa) = 0 := by
    simpa [φA, φB, Ideal.Quotient.mkₐ_eq_mk] using edK
  have G : u * algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z) u₁ * φB uB ^ 2 * φA uA * φA aA = 0 := by
    linear_combination φA uA * φB uB * edK' + φA uA ^ 2 * eWBs - φA uA * su * eK - u * φB uB * φA (T₁ uA) * eK +
      u * φB uB ^ 2 * eWA
  have hcB : algebraMap O (𝒰 O D.K (k + k + 1) ⧸ z) u₁ ≠ 0 := (map_ne_zero_iff _ hinj).2 u₁0
  have hε : φB uB ≠ 0 := fun h0 => huB (nzB _ h0)
  have hβ : φA uA ≠ 0 := fun h0 => huA (nzA _ h0)
  have hα : φA aA = 0 := by
    rcases mul_eq_zero.1 G with h1 | h1
    · rcases mul_eq_zero.1 h1 with h2 | h2
      · rcases mul_eq_zero.1 h2 with h3 | h3
        · rcases mul_eq_zero.1 h3 with h4 | h4
          · exact absurd h4 hu0
          · exact absurd h4 hcB
        · exact absurd ((pow_eq_zero_iff two_ne_zero).1 h3) hε
      · exact absurd h2 hβ
    · exact h1
  have haJ : aA ∈ hecke ((blk D b).locus (𝔜.pt a k) T) := nzA _ hα
  have hwa : (uT O D.K k).w ^ m * aA ∈ I a k b T (m + 1) := by
    refine (fA.toIsRibbon.pow_mul m 1 aA).2 ?_
    rw [fA.one]
    exact haJ
  have hur : uA * r ∈ I a k b T (m + 1) := by
    have := Ideal.add_mem _ hjA hwa
    simpa using this
  exact fA.cancel (m + 1) r uA huA hur
end moved2

section third
variable {p : ℕ} [Fact p.Prime] {D : Setting p}

theorem third_mark {S T₁ T₂ : D.K.Lev} (hov : ∀ w ∈ T₁, w ∈ T₂ → w ∈ S) {μ ν : Mark D.K} (h : μ.IsConjugateAtLevel S ν.el) :
    ∃ lam : Mark D.K, lam.Ok D ∧ lam.IsConjugateAtLevel T₁ ν.el ∧ lam.IsConjugateAtLevel T₂ μ.el := by
  obtain ⟨x, hx⟩ := h
  obtain ⟨a', ha', b', hb', hab⟩ := ArtinAllFields.EisensteinLadder.exists_mul_of_mem_pKer hov hx
  let aG : D.K.G := ⟨a', ArtinAllFields.EisensteinLadder.pKer_le ha'⟩
  let bG : D.K.G := ⟨b', ArtinAllFields.EisensteinLadder.pKer_le hb'⟩
  have hab' : ν.el⁻¹ * (x * μ.el * x⁻¹) = aG * bG := Subtype.ext (by simpa [aG, bG] using hab)
  obtain ⟨v, -, hv⟩ := exists_mark (T₁ ⊔ T₂) (ν.el * aG) ∅
  obtain ⟨y, hy⟩ := hv
  have h1 : ↑((ν.el * aG)⁻¹ * (y * (Mark.tame v 0 0).el * y⁻¹)) ∈ ArtinAllFields.EisensteinLadder.pKer T₁ :=
    ArtinAllFields.EisensteinLadder.pKer_anti (S := T₁) (S' := T₁ ⊔ T₂) le_rfl (fun _ hw => (le_sup_left : T₁ ≤ T₁ ⊔ T₂) hw) hy
  have h2 : ↑((ν.el * aG)⁻¹ * (y * (Mark.tame v 0 0).el * y⁻¹)) ∈ ArtinAllFields.EisensteinLadder.pKer T₂ :=
    ArtinAllFields.EisensteinLadder.pKer_anti (S := T₂) (S' := T₁ ⊔ T₂) le_rfl (fun _ hw => (le_sup_right : T₂ ≤ T₁ ⊔ T₂) hw) hy
  refine ⟨Mark.tame v 0 0, trivial, ⟨y, ?_⟩, ⟨x⁻¹ * y, ?_⟩⟩
  · have e : ν.el⁻¹ * (y * (Mark.tame v 0 0).el * y⁻¹) = aG * ((ν.el * aG)⁻¹ * (y * (Mark.tame v 0 0).el * y⁻¹)) := by
      group
    rw [e, Subgroup.coe_mul]
    exact Subgroup.mul_mem _ ha' h1
  · have hμ : μ.el = x⁻¹ * (ν.el * (aG * bG)) * x := by rw [← hab']; group
    have e : μ.el⁻¹ * (x⁻¹ * y * (Mark.tame v 0 0).el * (x⁻¹ * y)⁻¹) =
        x⁻¹ * (bG⁻¹ * ((ν.el * aG)⁻¹ * (y * (Mark.tame v 0 0).el * y⁻¹))) * x⁻¹⁻¹ := by
      rw [hμ]; group
    rw [e, Subgroup.coe_mul, Subgroup.coe_mul]
    refine ArtinAllFields.EisensteinLadder.conj_mem_pKer (x⁻¹).2 ?_
    rw [Subgroup.coe_mul]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hb') h2
end third

section final
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {𝔜 : Chain O A}
  {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)}

def Facts (𝔜 : Chain O A) (I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)) (m a k b : ℕ) (T : D.K.Lev) : Prop :=
  IsFamily (I a k b T) (𝔜.pt a k) b T ∧ IsFamily (I (a + (k + 1)) k b T) (𝔜.pt (a + (k + 1)) k) b T ∧
  rel₁ O D k T ≤ I a k b T m ∧ rel₁ O D k T ≤ I (a + (k + 1)) k b T m ∧
  rel₁ O D (k + k + 1) T ≤ I a (k + k + 1) b T m ∧ rel₁ O D (k + k + 1) T ≤ I a (k + k + 1) (k + 1 + b) T m ∧
  IsSwapStableAtLevel 𝔜 I a k b T ∧ IsUnobstructed₃ (𝔜.pt a k) T ∧ IsUnobstructed₃ (𝔜.pt (a + (k + 1)) k) T ∧ IsUnobstructed₃ (𝔜.pt a (k + k + 1)) T ∧
  (∀ c ∈ [0, k + 1], RankInduction₂.summand ((tied₀ D b k).locus (𝔜.pt a (k + k + 1)) T) c k = (blk D b).locus (𝔜.pt (a + c) k) T)

theorem facts (H : LadderSegmentFamilies 𝔜 I) {m a k b : ℕ} (h : IsSeg D a k b)
    (ih : Always A fun a n b S => rel₁ O D n S ≤ I a n b S m) : ∀ᶠ T in high A, Facts 𝔜 I m a k b T := by
  have hB : IsSeg D (a + (k + 1)) k b := ⟨dvd_add h.start h.len, h.len, h.block, h.le⟩
  have hlen : D.N ∣ k + k + 1 + 1 := by
    have := h.len
    rw [show k + k + 1 + 1 = (k + 1) + (k + 1) by ring]
    exact dvd_add this this
  have hD : IsSeg D a (k + k + 1) b := ⟨h.start, hlen, h.block, by have := h.le; omega⟩
  have hD' : IsSeg D a (k + k + 1) (k + 1 + b) := ⟨h.start, hlen, dvd_add h.len h.block, by have := h.le; omega⟩
  filter_upwards [H.family h, H.family hB, ih h, ih hB, ih hD, ih hD', H.swap_jet h,
    (𝔜.base a k).eventually_isUnobstructed.filter_mono high_le, (𝔜.base (a + (k + 1)) k).eventually_isUnobstructed.filter_mono high_le,
    (𝔜.base a (k + k + 1)).eventually_isUnobstructed.filter_mono high_le, (𝔜.tied_summands a h.le).filter_mono high_le]
    with T f1 f2 i1 i2 i3 i4 s u1 u2 u3 t
  exact ⟨f1, f2, i1, i2, i3, i4, s, u1, u2, u3, t⟩

theorem large_high : ∀ᶠ T in high A, T.Large :=
  (Filter.mem_inf_of_right (Filter.mem_principal_self {S : D.K.Lev | S.Large}) : {S : D.K.Lev | S.Large} ∈ high A)

theorem step (H : LadderSegmentFamilies 𝔜 I) (m : ℕ) (ih : Always A fun a n b S => rel₁ O D n S ≤ I a n b S m) :
    Always A fun a n b S => rel₁ O D n S ≤ I a n b S (m + 1) := by
  intro a k b h
  have hP := facts H h ih
  have hP' : ∀ᶠ T in far A, T ∈ {S : D.K.Lev | S.Large} → Facts 𝔜 I m a k b T := Filter.eventually_inf_principal.1 hP
  obtain ⟨S₀, hS₀l, hS₀⟩ := eventually_far.1 hP'
  have hbase := 𝔜.base a (k + k + 1)
  filter_upwards [(far_ge hS₀l).filter_mono high_le, H.level h, H.family h, far_isLevel.filter_mono high_le,
    hbase.eventually_isUnobstructed.filter_mono high_le] with S hS0 hlev hfam hSlev hU
  have dsc : ∀ T, D.IsLevel A.set T → T.Large → S ≤ T → ∀ x ∈ I a k b T (m + 1), x ∈ I a k b S (m + 1) := by
    intro T hT hTL hST x hx
    rw [(hlev T hT hTL hST).2 (m + 1)]
    have hp : (I a k b S 1).IsPrime := by rw [hfam.one]; exact hfam.prime
    exact le_sat hp (Ideal.mem_sup_left hx)
  refine Ideal.span_le.2 ?_
  rintro _ ⟨μ, ν, oμ, oν, hμν, rfl⟩
  obtain ⟨ψ₁, u₁, hu₁, hψ₁v, hψ₁VV, hψ₁far⟩ :=
    far_marks (A := A) (O := O) (fun _ : Unit => ν) (fun _ => oν) (fun _ _ _ => rfl) (fun _ => 1)
  have tmf₁ := hbase.tied_move h.le {ν.prime}
  obtain ⟨T₁, hST₁, hψT₁, tmT₁, hT₁l, hT₁L⟩ : ∃ T, S ≤ T ∧ ψ₁ ∈ T.homs O ∧ TM (𝔜.pt a (k + k + 1)) b {ν.prime} T ∧
      D.IsLevel A.set T ∧ T.Large := by
    have : ∀ᶠ T in high A, S ≤ T ∧ ψ₁ ∈ T.homs O ∧ TM (𝔜.pt a (k + k + 1)) b {ν.prime} T ∧ D.IsLevel A.set T ∧
        T.Large := by
      filter_upwards [(far_ge hSlev.1).filter_mono high_le, hψ₁far.filter_mono high_le, tmf₁.filter_mono high_le,
        far_isLevel.filter_mono high_le, large_high] with T a1 a2 a3 a4 a5
      exact ⟨a1, a2, a3, a4.1, a5⟩
    exact this.exists
  obtain ⟨f1, f2, i1, i2, i3, i4, s1, u1, u2, u3, t1⟩ := hS₀ T₁ hT₁l (le_trans hS0 hST₁) hT₁L
  obtain ⟨A', hA'A, hSA', hA'T⟩ := exists_subclass hSlev.1 T₁
  have hbase' : IsBase A' (𝔜.pt a (k + k + 1)) :=
    ⟨hbase.prime, ⟨⟨S, hSA'⟩, hU.ge⟩, hbase.spans, fun v hv => hbase.indep v (hA'A hv)⟩
  obtain ⟨ψ₂, u₂, hu₂, hψ₂v, hψ₂VV, hψ₂far⟩ :=
    far_marks (A := A') (O := O) (fun _ : Unit => μ) (fun _ => oμ) (fun _ _ _ => rfl) (fun _ => 1)
  have tmf₂ := hbase'.tied_move h.le {μ.prime}
  obtain ⟨T₂, hST₂, hψT₂, tmT₂, hT₂l, hT₂L⟩ : ∃ T, S ≤ T ∧ ψ₂ ∈ T.homs O ∧ TM (𝔜.pt a (k + k + 1)) b {μ.prime} T ∧
      D.IsLevel A'.set T ∧ T.Large := by
    have : ∀ᶠ T in high A', S ≤ T ∧ ψ₂ ∈ T.homs O ∧ TM (𝔜.pt a (k + k + 1)) b {μ.prime} T ∧ D.IsLevel A'.set T ∧
        T.Large := by
      filter_upwards [(far_ge hSA').filter_mono high_le, hψ₂far.filter_mono high_le, tmf₂.filter_mono high_le,
        far_isLevel.filter_mono high_le, large_high] with T a1 a2 a3 a4 a5
      exact ⟨a1, a2, a3, a4.1, a5⟩
    exact this.exists
  have hT₂A : D.IsLevel A.set T₂ := ⟨hT₂l.stable, fun w hw => (hT₂l.mem w hw).imp_right fun h => hA'A h⟩
  obtain ⟨g1, g2, j1, j2, j3, j4, s2, v1, v2, v3, t2⟩ := hS₀ T₂ hT₂A (le_trans hS0 hST₂) hT₂L
  have hov : ∀ w ∈ T₁, w ∈ T₂ → w ∈ S := fun w h1 h2 => by
    rcases hT₂l.mem w h2 with hw | hw
    · exact S.isLevel.pPlaces_subset hw
    · exact hA'T w hw h1
  obtain ⟨lam, olam, hl1, hl2⟩ := third_mark hov hμν
  have r1 := moved 𝔜 I h f1 f2 i1 i2 i3 i4 s1 u1 u2 u3 t1 olam oν hl1 hu₁ (by simpa using hψ₁v ()) hψ₁VV hψT₁ tmT₁
  have r2 := moved 𝔜 I h g1 g2 j1 j2 j3 j4 s2 v1 v2 v3 t2 olam oμ hl2 hu₂ (by simpa using hψ₂v ()) hψ₂VV hψT₂ tmT₂
  have := Ideal.sub_mem _ (dsc T₁ hT₁l hT₁L hST₁ _ r1) (dsc T₂ hT₂A hT₂L hST₂ _ r2)
  have e : μ.tr (uT O D.K k) - ν.tr (uT O D.K k) =
      (lam.tr (uT O D.K k) - ν.tr (uT O D.K k)) - (lam.tr (uT O D.K k) - μ.tr (uT O D.K k)) := by ring
  rw [SetLike.mem_coe, e]
  exact this

theorem rel₁_le (H : LadderSegmentFamilies 𝔜 I) (m : ℕ) : Always A fun a n b S => rel₁ O D n S ≤ I a n b S m := by
  induction m with
  | zero =>
    intro a n b h
    filter_upwards [H.family h] with S hS
    rw [hS.zero]
    exact le_top
  | succ m ih => exact step H m ih
end final

end ArtinAllFieldsProofs.RibbonJetWeight
