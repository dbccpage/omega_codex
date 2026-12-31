import Gln.ArtinConjecture.AllFieldsProofs.RankInduction.VerticalVectors.Vertical
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.VerticalErrorTwist
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false

variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n b m : ℕ} {S : D.K.Lev}

section span
variable {B : Type} [CommRing B] [Algebra O B]

theorem tw_lin {P : Sol D.K n B} {e₁ e₂ : 𝒰 O D.K n →ₗ[O] B} {ψ₁ ψ₂ : D.K.G → B}
    (h₁ : (uS O D.K n).map e₁ = P.tw ψ₁) (h₂ : (uS O D.K n).map e₂ = P.tw ψ₂) (c : B) :
    (uS O D.K n).map ⇑(c • e₁ + e₂) = P.tw (c • ψ₁ + ψ₂) := by
  have hw : ∀ {γ : Type} (F : Sol D.K n B → γ), F ((uS O D.K n).map e₁) = F (P.tw ψ₁) ∧ F ((uS O D.K n).map e₂) = F (P.tw ψ₂) :=
    fun F => ⟨congrArg F h₁, congrArg F h₂⟩
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · obtain ⟨a, b⟩ := hw fun P => P.w
    simp [Sol.tw, Par.tw] at a b ⊢; simp [a, b]
  · funext v g i
    obtain ⟨a, b⟩ := hw fun P => P.δ v g i
    simp [Sol.tw, Par.tw] at a b ⊢; simp [a, b]; ring
  · funext j
    obtain ⟨a, b⟩ := hw fun P => P.t j
    simp [Sol.tw] at a b ⊢; simp [a, b]
  · funext v g; ext i k
    · obtain ⟨a, b⟩ := hw fun P => (P.c v g).y i k
      simp [Sol.tw, scalarTwistElement] at a b ⊢; simp [a, b]; ring
    · obtain ⟨a, b⟩ := hw fun P => (P.c v g).e i
      simp [Sol.tw, scalarTwistElement] at a b ⊢; simp [a, b]; ring
  · funext g; ext i k
    · obtain ⟨a, b⟩ := hw fun P => (P.x g).y i k
      simp [Sol.tw, scalarTwistElement] at a b ⊢; simp [a, b]; ring
    · obtain ⟨a, b⟩ := hw fun P => (P.x g).e i
      simp [Sol.tw, scalarTwistElement] at a b ⊢; simp [a, b]; ring
  · funext v i
    obtain ⟨a, b⟩ := hw fun P => P.η v i
    simp [Sol.tw, twChart] at a b ⊢; simp [a, b]; ring
  · funext v; ext i k
    · obtain ⟨a, b⟩ := hw fun P => (P.j v).y i k
      simp [Sol.tw] at a b ⊢; simp [a, b]
    · obtain ⟨a, b⟩ := hw fun P => (P.j v).e i
      simp [Sol.tw] at a b ⊢; simp [a, b]

theorem tw_zero (P : Sol D.K n B) : (uS O D.K n).map ⇑(0 : 𝒰 O D.K n →ₗ[O] B) = P.tw 0 := by
  refine Sol.ext ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simp [Sol.tw, Par.tw]
  · funext v g i; simp [Sol.tw, Par.tw]
  · funext j; simp [Sol.tw]
  · funext v g; ext <;> simp [Sol.tw, scalarTwistElement]
  · funext g; ext <;> simp [Sol.tw, scalarTwistElement]
  · funext v i; simp [Sol.tw, twChart]
  · funext v; ext <;> simp [Sol.tw]

variable [IsDomain B] [CharZero B] [IsCNL B] [IsLocalHom (algebraMap O B)]

theorem twist_kill {Y : Ideal (𝒰 O D.K n)} (f : 𝒰 O D.K n →ₐ[O] B) [IsLocalHom f] (hY : Y ≤ RingHom.ker f) {α β : 𝒰 O D.K n}
    (H : ∀ ξ ∈ S.homs O, (∀ w : D.K.Prime, Wild w → ∀ g ∈ Dec w, ξ g = 0) →
      ∀ Dd ∈ Tan (AlgHom.id O (𝒰 O D.K n)) ∅, (uS O D.K n).map Dd = (uS O D.K n).tw (algebraMap O _ ∘ ξ) →
        (∀ r ∈ blockTriangularIdeal O D n b S, Dd r ∈ blockTriangularIdeal O D n b S) → β * Dd α - α * Dd β ∈ Y)
    {ψ : D.K.G → B} (hψ : ψ ∈ S.homs B) (hw : ∀ w : D.K.Prime, Wild w → ∀ g ∈ Dec w, ψ g = 0)
    {e : 𝒰 O D.K n →ₗ[O] B} (he : e ∈ Tan f ∅) (ee : (uS O D.K n).map e = ((uS O D.K n).map f).tw ψ) :
    f β * e α = f α * e β := by
  let P := (uS O D.K n).map f
  let Q (ψ : D.K.G → B) : Prop := ∃ e ∈ Tan f ∅, (uS O D.K n).map e = P.tw ψ ∧ f β * e α = f α * e β
  have hQ : Q ψ := by
    refine Submodule.span_induction (p := fun ψ _ => Q ψ) ?_ ?_ ?_ ?_ (homs_span (O := O) hψ)
    · rintro _ ⟨ξ, ⟨hξ, hz⟩, rfl⟩
      obtain ⟨Dd, hD, eD, -, ht, -⟩ := exists_twist (n := n) hξ
      refine ⟨f.toLinearMap ∘ₗ Dd, ⟨fun a c => by simp [hD.1], by simp⟩, ?_, ?_⟩
      · calc (uS O D.K n).map ⇑(f.toLinearMap ∘ₗ Dd) = ((uS O D.K n).map Dd).map f := rfl
          _ = ((uS O D.K n).tw (algebraMap O _ ∘ ξ)).map (f : 𝒰 O D.K n →+* B) := by rw [eD]; rfl
          _ = _ := by
            rw [sol_tw_map]
            congr 1; funext g; exact f.commutes (ξ g)
      · have := hY (H ξ hξ (fun w h g hg => hz g (hw w h g hg)) Dd hD eD (ht b))
        simpa [RingHom.mem_ker, sub_eq_zero] using this
    · exact ⟨0, zero_mem _, tw_zero P, by simp⟩
    · rintro x y - - ⟨e₁, t₁, m₁, q₁⟩ ⟨e₂, t₂, m₂, q₂⟩
      refine ⟨(1 : B) • e₁ + e₂, add_mem (Submodule.smul_mem _ _ t₁) t₂, ?_, ?_⟩
      · rw [tw_lin m₁ m₂, one_smul]
      · simp; linear_combination q₁ + q₂
    · rintro c x - ⟨e₁, t₁, m₁, q₁⟩
      refine ⟨c • e₁ + 0, add_mem (Submodule.smul_mem _ _ t₁) (zero_mem _), ?_, ?_⟩
      · rw [tw_lin m₁ (tw_zero P), add_zero]
      · simp; linear_combination c * q₁
  obtain ⟨e', t', m', q'⟩ := hQ
  rwa [Ser.tan_ext f he t' (apply_X_eq_of_uS_map_eq (tan_one he) (tan_one t') (ee.trans m'.symm))]

end span

variable {a : ℕ} {𝔜 : Chain O A} {I : ℕ → ∀ n, ℕ → D.K.Lev → ℕ → Ideal (𝕋 O D.K n)} {V : ℕ → Ideal (𝔹 O D)}

set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1000000 in
theorem vertical (H : LadderSegmentFamilies 𝔜 I) (hV : IsLocal V (ordinaryBlockComponent O D)) (m0 : 0 < m)
    (hm : Always A fun a n b S => Into (I a n b S) V (𝔜.pt a n) b S m) :
    Always A fun a n b S => ∀ Y, Y = (blk D b).locus (𝔜.pt a n) S →
      ∀ d ∈ Tan (mkₐ O Y) Y, (∀ v ∈ DistinguishedWildPrimes D, ∀ g i l, d (((uS O _ _).c v g).y i l) = 0) →
        ∀ v g α β, ErrorRationalFunction (I a n b S) V (𝔜.pt a n) b S m v g α β → mkₐ O Y β * d α = mkₐ O Y α * d β := by
  intro a n b h
  have h' : IsSeg D (a + (n + 1)) n b := ⟨dvd_add h.start h.len, h.len, h.block, h.le⟩
  filter_upwards [H.swap_err hV m0 hm h, H.family h', hm h',
    ((𝔜.base a (n + n + 1)).tied_move h.le ∅).filter_mono high_le,
    (𝔜.tied_summands a h.le).filter_mono high_le,
    ((𝔜.base a (n + n + 1)).eventually_isUnobstructed).filter_mono high_le,
    ((𝔜.base (a + (n + 1)) n).eventually_isUnobstructed).filter_mono high_le] with S hswap F hModuleSystemIntoStatement hmove hsum U U'
  rintro Y rfl d hd hvert v g α β E
  set z := (tied₀ D b n).locus (𝔜.pt a (n + n + 1)) S with hz
  have e0 : summand z 0 n = (blk D b).locus (𝔜.pt a n) S := by simpa using hsum 0 (by simp)
  have e1 : summand z (n + 1) n = (blk D b).locus (𝔜.pt (a + (n + 1)) n) S := hsum (n + 1) (by simp)
  have hzero : β ∈ (blk D b).locus (𝔜.pt a n) S →
      mkₐ O ((blk D b).locus (𝔜.pt a n) S) β * d α = mkₐ O ((blk D b).locus (𝔜.pt a n) S) α * d β := fun hβ => by
    rw [mkₐ_eq_mk, eq_zero_iff_mem.2 hβ, hd.2 β hβ, zero_mul, mul_zero]
  by_cases hr : (uT O D.K n).f S v g ∈ hecke ((blk D b).locus (𝔜.pt (a + (n + 1)) n) S)
  swap
  · refine hzero ?_
    have := hswap v g α β 1 0 E (err_one F hV U' h.le hr)
    rw [map_zero, mul_zero, map_one, one_mul, zero_sub, neg_mem_iff] at this
    exact e0.le this
  obtain ⟨α', β', hβ', E', inv⟩ := exists_err_twist F hV U' h.le hModuleSystemIntoStatement v g hr
  have std : (tied₀ D b n).Std (n + n + 1) b :=
    ⟨fun _ _ _ => rfl, fun w hw => ⟨hw, ⟨n, by omega⟩, id, Or.inl (by have := h.le; omega)⟩⟩
  have hAt := U.at_of_std std
  haveI : z.IsPrime := (U.nice hAt).prime
  haveI : IsCNL (𝒰 O D.K (n + n + 1) ⧸ z) := U.isCompleteNoetherianLocal_locus hAt
  have p0 : (p : 𝒰 O D.K (n + n + 1)) ∉ z := fun hp => (U.p_mem hAt).1 hp
  have inj : Function.Injective (algebraMap O (𝒰 O D.K (n + n + 1) ⧸ z)) := by
    rw [RingHom.injective_iff_ker_eq_bot]
    by_contra hk
    have hmax := (RingHom.ker_isPrime (algebraMap O (𝒰 O D.K (n + n + 1) ⧸ z))).isMaximal hk
    have hp : algebraMap O (𝒰 O D.K (n + n + 1) ⧸ z) (p : O) = 0 := by
      rw [← RingHom.mem_ker, IsLocalRing.eq_maximalIdeal hmax]; exact IsScal.p_mem
    rw [map_natCast, ← map_natCast (Ideal.Quotient.mk z), eq_zero_iff_mem] at hp
    exact p0 hp
  haveI : CharZero (𝒰 O D.K (n + n + 1) ⧸ z) := charZero_of_injective_algebraMap inj
  haveI : IsDomain (𝒰 O D.K (n + n + 1) ⧸ z) := Ideal.Quotient.isDomain z
  haveI : Nontrivial (𝒰 O D.K (n + n + 1) ⧸ z) := IsDomain.toNontrivial
  haveI lmk : IsLocalHom (Ideal.Quotient.mk z) := IsLocalHom.of_surjective _ mk_surjective
  haveI : IsLocalHom (algebraMap O (𝒰 O D.K (n + n + 1) ⧸ z)) :=
    ⟨fun a ha => (AnalyticLocalRing.loc (O := O) (B := 𝒰 O D.K (n + n + 1))).map_nonunit a (lmk.map_nonunit _ ha)⟩
  let φ₀ := (mkₐ O z).comp (subMap O D.K (n + n + 1) 0 n)
  let φ₁ := (mkₐ O z).comp (subMap O D.K (n + n + 1) (n + 1) n)
  haveI : IsLocalHom φ₁ :=
    ⟨fun a ha => (Ser.isLocalHom_ser (subMap O D.K (n + n + 1) (n + 1) n)).map_nonunit a (lmk.map_nonunit _ ha)⟩
  let ι := Ideal.quotientMapₐ z (subMap O D.K (n + n + 1) 0 n) e0.ge
  have hd₁ : ι.toLinearMap ∘ₗ d ∈ Tan φ₀ (summand z 0 n : Set _) :=
    ⟨fun x y => by simp [hd.1]; rfl, fun x hx => by simp [hd.2 x (e0.le hx)]⟩
  obtain ⟨u, hu, d', hd', ψ, hψ, hwild, hA, hB⟩ := hmove z rfl (ι.toLinearMap ∘ₗ d) hd₁ fun w hw g i l => by simp [hvert w hw g i l]
  have he : d' ∘ₗ (subMap O D.K (n + n + 1) (n + 1) n).toLinearMap ∈ Tan φ₁ ∅ := ⟨fun x y => by simp [φ₁, hd'.1], by simp⟩
  have key := twist_kill φ₁ (fun x hx => eq_zero_iff_mem.2 (e1.ge hx)) inv hψ (fun w h g hg => hwild w (.inl h) g hg) he hB
  have hs := hswap v g α β α' β' E E'
  have hmul : φ₀ α * φ₁ β' = φ₁ α' * φ₀ β := by
    simpa [φ₀, φ₁, mkₐ_eq_mk] using Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _ |>.2 hs
  have hder := hd'.2 _ hs
  rw [map_sub, hd'.1, hd'.1, hA, hA, sub_eq_zero] at hder
  have hne : φ₁ β' ≠ 0 := fun e => hβ' (e1.le (Ideal.mem_comap.2 (eq_zero_iff_mem.1 e)))
  have res : φ₀ β * (u * ι (d α)) = φ₀ α * (u * ι (d β)) := by
    refine deriv_cross hmul hne ?_ key
    simp only [φ₀, φ₁, AlgHom.comp_apply, LinearMap.comp_apply, AlgHom.toLinearMap_apply] at hder ⊢
    linear_combination hder
  have : ι (mkₐ O _ β * d α) = ι (mkₐ O _ α * d β) := by
    rw [map_mul, map_mul]
    refine mul_left_cancel₀ hu ?_
    change u * (φ₀ β * ι (d α)) = u * (φ₀ α * ι (d β))
    linear_combination res
  exact Ideal.quotientMap_injective' (H := e0.ge) (h := e0.le) this

end ArtinAllFieldsProofs.VerticalErrorTwist
