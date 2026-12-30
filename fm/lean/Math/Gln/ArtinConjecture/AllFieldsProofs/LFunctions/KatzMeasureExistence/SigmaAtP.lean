import Gln.ArtinConjecture.AllFieldsProofs.Statements.KatzMeasureRankOne.Properties
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.TwistParameter
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PlacesAboveP

set_option autoImplicit false
set_option maxSynthPendingDepth 3
set_option maxHeartbeats 800000

noncomputable section

open ArtinSoluble ArtinSoluble.Z Polynomial Filter Pointwise

namespace ArtinAllFieldsLemmas.KatzMeasureExistenceAtP

variable {p : ℕ} [Fact p.Prime]

theorem field_eq {π π' : Form} (h : π'.G = π.G) : π'.K = π.K := by
  rw [← InfiniteGalois.fixedField_fixingSubgroup π'.K, ← InfiniteGalois.fixedField_fixingSubgroup π.K]
  exact congrArg _ h

theorem isPadicAvatar_triv {ι : ℂ →+* ℂ_[p]} {π : Form} (h : ArtinAllFieldsProofs.Z.G.IsTriv π) : π.IsPadicAvatar ι 1 where
  rank := h.1
  char := ⟨continuousOn_const, rfl, by simp, by simp⟩
  frob := Filter.Eventually.of_forall fun v φ _ => by simp [Form.H, h.2 v]

theorem eventually_H_eq_of_isPadicAvatar {ι : ℂ →+* ℂ_[p]} {π : Form} {χ : GQ → ℂ_[p]} (a : π.IsPadicAvatar ι χ) :
    ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → π.H ι v = 1 - C (χ φ) * X := a.frob

theorem twist_rank {ι : ℂ →+* ℂ_[p]} {γ π' : Form} (t : γ.IsTwist ι 1 π') : π'.N = γ.N := by
  obtain ⟨P, hP⟩ := γ.exists_isCusp
  obtain ⟨Q, hQ⟩ := π'.exists_isCusp
  have hK : π'.K = γ.K := field_eq t.field
  obtain ⟨K', φ, x, o, s, k, i⟩ := π'
  dsimp only at hK
  subst hK
  exact (t.cusp hP IsPadicAvatar₂.one hQ).1.symm

theorem norm_char {K : IntermediateField ℚ Qb} [NumberField K] {S : Set QPlace} {χ : GQ → ℂ_[p]}
    (c : IsChar K.fixingSubgroup S χ) {g : GQ} (h : g ∈ K.fixingSubgroup) : ‖χ g‖ = 1 := by
  have cl : IsClosed (K.fixingSubgroup : Set GQ) := K.fixingSubgroup_isClosed
  let f : K.fixingSubgroup →* ℂ_[p] := ⟨⟨(χ ·), c.one⟩, fun a b => c.mul _ a.2 _ b.2⟩
  obtain ⟨M, hM⟩ := cl.isCompact.exists_bound_of_continuousOn c.cont
  have le (g) : ‖f g‖ ≤ 1 := not_lt.1 fun h => (pow_unbounded_of_one_lt M h).elim fun n h =>
    h.not_ge (by rw [← norm_pow, ← map_pow]; exact hM _ (g ^ n).2)
  refine (le ⟨g, h⟩).antisymm (le_trans ?_ (mul_le_of_le_one_right (norm_nonneg _) (le ⟨g, h⟩⁻¹)))
  rw [← norm_mul, ← map_mul, mul_inv_cancel, map_one, norm_one]

theorem mem_P_or (B : Base p) {v : QPlace} (h : v.char = p) : v ∈ B.P false ∨ v ∈ B.P true := by
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace h
  simp only [Base.P, B.placesOf_eq]
  by_cases m : g ∈ B.E
  · exact .inl ⟨g, by simp [Base.type, m], rfl⟩
  · exact .inr ⟨g, by simp [Base.type, m], rfl⟩

theorem char_ne {B : Base p} {G : Subgroup GQ} {S T : Set QPlace} (M : B.IsModulus false G S T) {v : QPlace}
    (h : v ∉ S) : v.char ≠ p := fun e => h <| (mem_P_or B e).elim (fun m => M.sub (M.P_sub m))
      fun m => (M.ConjugatePlaces_subset m).1

def lev (π : Form) (S : Set QPlace) : Set QPlace := S ∪ {v | v ∉ S ∧ ¬ π.Unr v}

theorem unr_smul {π : Form} {g : GQ} (hg : g ∈ π.G) (v : QPlace) : π.Unr (g • v) ↔ π.Unr v := by
  have e : π.pl (g • v) = π.pl v := (PartialLFunctionIdentity.place_eq_iff_exists_smul₃.2 ⟨g, hg, rfl⟩).symm
  unfold Form.Unr
  rw [e]

theorem finitePrime_lev {B : Base p} {π : Form} {S T : Set QPlace} {χ : GQ → ℂ_[p]} (M : B.IsModulus false π.G S T)
    (a : π.IsPadicAvatar B.ι χ) : IsFinitePlaceSet π.G (lev π S) where
  stable := fun g hg v hv => by
    by_cases m : g • v ∈ S
    · exact .inl m
    · refine .inr ⟨m, ?_⟩
      rcases hv with hv | hv
      · exact absurd (M.finS.stable g hg v hv) m
      · rw [unr_smul hg]; exact hv.2
  finite := by
    obtain ⟨n, hn⟩ := PartialLFunctionIdentity.ae_iff.1 (PartialLFunctionIdentity.ae_unr a)
    refine (M.finS.finite.union (Set.finite_Iio n)).subset ?_
    rintro _ ⟨v, hv | ⟨hv, u⟩, rfl⟩
    · exact .inl ⟨v, hv, rfl⟩
    · exact .inr (Set.mem_Iio.2 (not_le.1 fun le => u ((a.loc (char_ne M hv)).1.2 (hn v le))))

theorem isFn_mul {G : Subgroup GQ} {S S' : Set QPlace} {χ f : GQ → ℂ_[p]} (c : IsChar G Set.univ χ)
    (hf : IsFn G S f) (le : S ⊆ S') (u : ∀ v ∉ S', ∀ i ∈ G, i ∈ v.I → χ i = 1) : IsFn G S' (χ * f) where
  cont := c.cont.mul hf.cont
  comm := fun g hg a ha b hb => by
    simp only [Pi.mul_apply, hf.comm g hg a ha b hb, c.mul g hg _ (mul_mem ha hb), c.mul g hg _ (mul_mem hb ha),
      c.mul a ha b hb, c.mul b hb a ha, mul_comm (χ a) (χ b)]
  unr := fun v hv g hg i hi hI => by
    simp only [Pi.mul_apply, c.mul g hg i hi, u v hv i hi hI, mul_one, hf.unr v (fun m => hv (le m)) g hg i hi hI]

theorem bracket_iff (π : Form) {S S' T : Set QPlace} (le : S ⊆ S')
    (h : ∀ v ∈ S', v ∉ S → π.euler (π.pl v) = 1) (F : ℂ → ℂ) : π.IsBracket S T F ↔ π.IsBracket S' T F := by
  have key : ∀ (s L : ℂ), HasProd (fun w : {w // w ∉ π.pl '' S} => ((π.euler w.1).eval (((LocalCorrespondence.lf w.1).q:ℂ)^(-s)))⁻¹) L ↔
      HasProd (fun w : {w // w ∉ π.pl '' S'} => ((π.euler w.1).eval (((LocalCorrespondence.lf w.1).q:ℂ)^(-s)))⁻¹) L := fun s L => by
    let f : RamanujanSelberg.Pl π.K → ℂ := fun w => ((π.euler w).eval (((LocalCorrespondence.lf w).q:ℂ)^(-s)))⁻¹
    have e : (π.pl '' S)ᶜ.mulIndicator f = (π.pl '' S')ᶜ.mulIndicator f := by
      funext w
      by_cases a : w ∈ π.pl '' S
      · simp [a, Set.image_mono le a]
      by_cases b : w ∈ π.pl '' S'
      · obtain ⟨v, hv, rfl⟩ := b
        simp [a, Set.mem_image_of_mem _ hv, f, h v hv fun m => a ⟨v, m, rfl⟩]
      · simp [a, b]
    exact (hasProd_subtype_iff_mulIndicator (f := f) (s := (π.pl '' S)ᶜ)).trans
      ((Iff.of_eq (congrArg (fun u => HasProd u L) e)).trans (hasProd_subtype_iff_mulIndicator (f := f) (s := (π.pl '' S')ᶜ)).symm)
  simp only [Form.IsBracket, key]

theorem bracket_eq (π : Form) {S S' T : Set QPlace} (le : S ⊆ S')
    (h : ∀ v ∈ S', v ∉ S → π.euler (π.pl v) = 1) : π.bracket S T = π.bracket S' T :=
  congrArg Classical.epsilon (funext fun F => propext (bracket_iff π le h F))

theorem main (B : Base p) (hB : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (hL : LocalCorrespondence.LLC) (h₀ : ArtinAllFieldsProofs.C.KatzMeasureRankOne.TrivExists) (hA : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarExists)
    (hD : ArtinAllFieldsProofs.C.KatzMeasureRankOne.PadicAvatarDiv) (π : Form) (S : Set QPlace) (hN : π.N = 1) (hE : π.G ≤ B.E)
    (M : B.IsModulus false π.G S (B.P false)) : ∃ θ, B.IsKatz false π S (B.P false) θ := by
  obtain ⟨π₀, hG₀, triv⟩ := h₀ hL π hN
  obtain ⟨χ, a⟩ := hA B.ι π hN
  have le : S ⊆ lev π S := Set.subset_union_left
  have fin := finitePrime_lev M a
  have M' : B.IsModulus false π₀.G (lev π S) (B.P false) := by
    rw [hG₀]
    exact ⟨fin, M.finT, M.P_sub, M.sub.trans le, M.ConjugatePlaces_subset.trans (Set.sdiff_subset_sdiff_left le)⟩
  have K₀ := hB.isKatz π₀ (lev π S) triv (hG₀.trans_le hE) M'
  have hu : ∀ v ∉ lev π S, ∀ i ∈ π.G, i ∈ v.I → χ i = 1 := fun v hv =>
    (a.loc (char_ne M fun m => hv (le m))).1.1 (not_not.1 fun u => hv (.inr ⟨fun m => hv (le m), u⟩))
  refine ⟨(B.katz false π₀ (lev π S)).comp (LinearMap.mulLeft ℂ_[p] χ), ?_, ?_⟩
  · intro f hf r hr
    refine K₀.bound (χ * f) (by rw [hG₀]; exact isFn_mul a.char hf le hu) r fun g hg => ?_
    rw [hG₀] at hg
    rw [Pi.mul_apply, norm_mul, norm_char a.char hg, one_mul]
    exact hr g hg
  · intro χ' π' hc t crit
    obtain ⟨β, hβ, b⟩ := t.alg
    obtain ⟨γ₁, hγ₁, c₁⟩ := hD hL B.ι π₀ β 1 χ' (hG₀.trans hβ.symm) (isPadicAvatar_triv triv) b
    obtain ⟨γ, hγ, c⟩ := hD hL B.ι π γ₁ χ (1 / χ') (hγ₁.trans hG₀).symm a c₁
    rw [show χ / (1 / χ') = χ * χ' by funext g; simp] at c
    have frobs : ∀ᶠ v in almostAll, ∀ φ, IsFrob π.G v φ → π'.H B.ι v = 1 - C ((χ * χ') φ) * X := by
      filter_upwards [a.frob, t.frob] with v ha ht φ hφ
      rw [ht φ hφ, ha φ hφ]
      simp [mul_assoc]
    have t₀ : π₀.IsTwist B.ι (χ * χ') π' :=
      { field := t.field.trans hG₀.symm
        alg := ⟨γ, hγ.trans hG₀.symm, c⟩
        frob := by
          filter_upwards [frobs] with v hv φ hφ
          rw [hv φ (hG₀ ▸ hφ)]
          simp [Form.H, triv.2 v] }
    have t₁ : γ.IsTwist B.ι 1 π' :=
      { field := t.field.trans hγ.symm
        alg := ⟨π₀, hG₀.trans hγ.symm, isPadicAvatar_triv triv⟩
        frob := by
          filter_upwards [frobs, c.frob] with v hv hc φ hφ
          rw [hv φ (hγ ▸ hφ), hc φ hφ]
          simp }
    have av : π'.IsPadicAvatar B.ι (χ * χ') :=
      { rank := (twist_rank t₁).trans c.rank
        char := by rw [t.field, ← hγ]; exact c.char
        frob := by rw [t.field]; exact frobs }
    have cm : IsChar π₀.G (lev π S) (χ * χ') := by
      rw [hG₀]
      refine ⟨a.char.cont.mul hc.cont, by simp [a.char.one, hc.one], fun x hx y hy => ?_, fun v hv i hi hI => ?_⟩
      · simp only [Pi.mul_apply, a.char.mul x hx y hy, hc.mul x hx y hy]; ring
      · simp [hu v hv i hi hI, hc.unr v (fun m => hv (le m)) i hi hI]
    obtain ⟨br, val⟩ := K₀.val (χ * χ') π' cm t₀ crit
    have ram : ∀ v ∈ lev π S, v ∉ S → π'.euler (π'.pl v) = 1 := fun v hv hn => by
      rcases hv with hv | ⟨-, u⟩
      · exact absurd hv hn
      refine (av.loc (char_ne M hn)).2.2 fun u' => u ((a.loc (char_ne M hn)).1.2 fun i hi hI => ?_)
      have := (av.loc (char_ne M hn)).1.1 u' i (t.field.symm ▸ hi) hI
      simpa [hc.unr v hn i hi hI] using this
    have e := bracket_eq π' (T := B.P false) le ram
    refine ⟨by rw [e]; exact (bracket_iff π' le ram _).2 br, ?_⟩
    show B.katz false π₀ (lev π S) (χ * χ') = _
    rw [val, Form.Val, Form.Val, e]

end ArtinAllFieldsLemmas.KatzMeasureExistenceAtP

theorem ArtinAllFieldsProofs.C.KatzMeasureRankOne.isKatzAtPrimesOverP_holds : ArtinAllFieldsProofs.C.KatzMeasureRankOne.IsKatzAtPrimesOverP := by
  unfold ArtinAllFieldsProofs.C.KatzMeasureRankOne.IsKatzAtPrimesOverP
  intro p _ B _ hB hL h₀ hA hD π S hN hE M
  exact Classical.epsilon_spec (ArtinAllFieldsLemmas.KatzMeasureExistenceAtP.main B hB hL h₀ hA hD π S hN hE M)
