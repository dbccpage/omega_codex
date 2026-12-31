import Gln.ArtinConjecture.AllFieldsProofs.LFunctions.KatzMeasureRankOne.FieldExtensionTransport
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.AlgebraicCharacters
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.PadicCharacterWeight
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.Zeta.TypesAndPlaces
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.Twists
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.BaseChange
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsLemmas.KatzMeasureFieldExtension
open ArtinSoluble ArtinSoluble.Z Polynomial Filter Function Pointwise

variable {p : ℕ} [Fact p.Prime] {ι : ℂ →+* ℂ_[p]} {B : Base p} {π π' π₀ : Form} {S T : Set QPlace}
  {G : Subgroup GQ} {ψ χ : GQ → ℂ_[p]}

theorem alg_of (a : π.IsPadicAvatar B.ι χ) : ∃ k : GQ → ℤ, C.IsAlg B π.G χ k ∧ ∀ g, π.wt g = {k g} := by
  obtain ⟨η, l, h, -⟩ := a.exists_hecke
  exact ⟨l ∘ C.Zeta.emb π.K, ⟨π, rfl, a, fun g => h.weights _⟩, fun g => h.weights _⟩

theorem twist_unique {π'' : Form} (t : π.IsTwist ι χ π') (t' : π.IsTwist ι χ π'') : π'.IsConj 1 π'' :=
  PartialLFunctionIdentity.isConj t t' ⟨fun g => by simp, .of_forall fun v => by simp⟩ fun g _ => by simp

theorem twist_alg (t : π.IsTwist B.ι χ π') : ∃ k, C.IsAlg B π.G χ k ∧ π'.N = π.N ∧ ∀ g, π'.wt g = (π.wt g).image (· + k g) := by
  obtain ⟨α, e, a⟩ := t.alg
  obtain ⟨k, hk, -⟩ := alg_of a
  rw [e] at hk
  obtain ⟨π'', t'', hN, hw⟩ := ArtinSoluble.Z.PadicHeckeCharacter.exists_twist π hk
  have c := X.D10.FactorInvariance.conj (twist_unique t'' t)
  exact ⟨k, hk, c.2.2.1.trans hN, fun g => by rw [c.2.1, mul_one, hw]⟩

theorem isPadicAvatar_mul_of_isTwist (a : π.IsPadicAvatar B.ι ψ) (t : π.IsTwist B.ι χ π') : π'.IsPadicAvatar B.ι (ψ * χ) := by
  obtain ⟨k, -, hN, -⟩ := twist_alg t
  refine ⟨hN.trans a.rank, t.field ▸ PadicHeckeCharacter.char_mul a.char (PartialLFunctionIdentity.isChar t), ?_⟩
  filter_upwards [a.frob, t.frob] with v x y φ f
  rw [t.field] at f
  rw [y φ f, x φ f]
  simp [mul_assoc]

theorem isPadicAvatar_one_of_isTriv (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) : π₀.IsPadicAvatar ι 1 :=
  ⟨h.1, ⟨continuousOn_const, rfl, fun _ _ _ _ => by simp, fun _ _ _ _ _ => rfl⟩, .of_forall fun v φ _ => by
    simp [Form.H, h.2 v]⟩

theorem triv_twist (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (e : π'.G = π₀.G) (a : π'.IsPadicAvatar ι χ) : π₀.IsTwist ι χ π' := by
  refine ⟨e, ⟨π', e, a⟩, ?_⟩
  filter_upwards [a.frob] with v x φ f
  rw [x φ (e ▸ f)]
  simp [Form.H, h.2 v]

theorem wt_triv (B : Base p) (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (g : GQ) : π₀.wt g = {0} := by
  obtain ⟨k, hk, hw⟩ := alg_of (B := B) (isPadicAvatar_one_of_isTriv h)
  have := hk.unique (C.IsAlg.of_finite (Form.isOpen π₀) (isPadicAvatar_one_of_isTriv (ι := B.ι) h).char one_pos fun _ _ => by simp)
  simp [hw, this]

theorem norm_char {k : GQ → ℤ} (h : C.IsAlg B G χ k) {g : GQ} (m : g ∈ G) : ‖χ g‖ = 1 := by
  obtain ⟨o, ν, c, -, e⟩ := ArtinSoluble.Z.PadicHeckeCharacter.isAlg_iff.1 h
  rw [← e g m, P.norm_toCp_eq, PadicHeckeCharacter.char_norm o c m]

theorem isFn_mul {S' : Set QPlace} {f : GQ → ℂ_[p]} (c : IsChar G S' ψ) (h : IsFn G S f) (sub : S ⊆ S') :
    IsFn G S' (ψ * f) where
  cont := c.cont.mul h.cont
  comm g hg x hx y hy := by
    simp only [Pi.mul_apply, h.comm g hg x hx y hy, c.mul g hg _ (mul_mem hx hy), c.mul g hg _ (mul_mem hy hx),
      c.mul x hx y hy, c.mul y hy x hx]
    ring
  unr v hv g hg i hi hI := by
    simp only [Pi.mul_apply, h.unr v (fun h => hv (sub h)) g hg i hi hI, c.mul g hg i hi, c.unr v hv i hi hI, mul_one]

theorem char_mono {S' : Set QPlace} (c : IsChar G S χ) (sub : S ⊆ S') : IsChar G S' χ :=
  ⟨c.cont, c.one, c.mul, fun v hv => c.unr v fun h => hv (sub h)⟩

def ram (G : Subgroup GQ) (χ : GQ → ℂ_[p]) : Set QPlace := {v | ∃ i ∈ G, i ∈ v.I ∧ χ i ≠ 1}

theorem ram_finitePrime (a : π.IsPadicAvatar ι χ) : IsFinitePlaceSet π.G (ram π.G χ) := by
  refine ⟨fun g hg v ⟨i, hi, hI, ne⟩ => ⟨g * i * g⁻¹, mul_mem (mul_mem hg hi) (inv_mem hg), ?_, ?_⟩, ?_⟩
  · rw [QPlace.mem_I_smul]; simpa [mul_assoc] using hI
  · have e := a.char.mul g hg g⁻¹ (inv_mem hg)
    rw [mul_inv_cancel, a.char.one] at e
    rwa [a.char.mul _ (mul_mem hg hi) _ (inv_mem hg), a.char.mul g hg i hi, mul_right_comm, ← e, one_mul]
  · obtain ⟨n, hn⟩ := PartialLFunctionIdentity.ae_iff.1 (PartialLFunctionIdentity.ae_unr a)
    refine (Set.finite_Iio n).subset ?_
    rintro _ ⟨v, ⟨i, hi, hI, ne⟩, rfl⟩
    exact not_le.1 fun l => ne (hn v l i hi hI)

theorem isFinPl_union (h : IsFinitePlaceSet G S) (k : IsFinitePlaceSet G T) : IsFinitePlaceSet G (S ∪ T) :=
  ⟨fun g hg v hv => hv.imp (h.stable g hg v) (k.stable g hg v), by rw [Set.image_union]; exact h.finite.union k.finite⟩

theorem char_of_ram (a : π.IsPadicAvatar ι χ) : IsChar π.G (S ∪ ram π.G χ) χ :=
  ⟨a.char.cont, a.char.one, a.char.mul, fun v hv i hi hI => by_contra fun ne => hv (.inr ⟨i, hi, hI, ne⟩)⟩

theorem above_p {s : Bool} (m : B.IsModulus s G S T) {v : QPlace} (hv : v.char = p) : v ∈ S := by
  obtain ⟨g, rfl⟩ := B.exists_inducedPlace hv
  have key (t : Bool) (h : g ∈ B.type t) : B.inducedPlace g ∈ B.P t := (B.placesOf_eq _).ge ⟨g, h, rfl⟩
  by_cases h : g ∈ B.type s
  · exact m.sub (m.P_sub (key s h))
  · exact (m.ConjugatePlaces_subset (key (!s) (by cases s <;> simpa [Base.type] using h))).1

theorem isBracket_ram {R : Set QPlace} (hS : IsFinitePlaceSet π.G S) (hR : IsFinitePlaceSet π.G R)
    (one : ∀ v ∈ R, v ∉ S → π.euler (π.pl v) = 1) : π.IsBracket (S ∪ R) T = π.IsBracket S T := by
  have st {U : Set QPlace} (hU : IsFinitePlaceSet π.G U) (v : QPlace) : π.pl v ∈ π.pl '' U ↔ v ∈ U := by
    refine ⟨?_, Set.mem_image_of_mem _⟩
    rintro ⟨w, hw, e⟩
    obtain ⟨g, hg, rfl⟩ := PartialLFunctionIdentity.place_eq_iff_exists_smul₃.1 e
    exact hU.stable g hg w hw
  refine funext fun F => propext ?_
  classical
  simp only [Form.IsBracket]
  refine and_congr_right' (exists_congr fun x => forall₂_congr fun s _ => exists_congr fun P => and_congr_left fun _ => ?_)
  let g : RamanujanSelberg.Pl π.K → ℂ := fun w => ((π.euler w).eval (((LocalCorrespondence.lf w).q : ℂ) ^ (-s)))⁻¹
  refine (hasProd_subtype_iff_mulIndicator (s := (π.pl '' (S ∪ R))ᶜ) (f := g)).trans (.trans ?_
    (hasProd_subtype_iff_mulIndicator (s := (π.pl '' S)ᶜ) (f := g)).symm)
  refine Iff.of_eq (congrArg (fun f => HasProd f P _) (funext fun w => ?_))
  obtain ⟨v, rfl⟩ : ∃ v, π.pl v = w := C.Zeta.place_surjective_of_field π.K w
  simp only [Set.mulIndicator_apply, Set.mem_compl_iff, st hS, st (isFinPl_union hS hR), Set.mem_union, not_or]
  by_cases h : v ∈ S <;> by_cases h' : v ∈ R <;> simp [h, h']
  simp [g, one v h' h]

theorem exists_katz (Z : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (le : π.G ≤ B.E) (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (e : π₀.G = π.G)
    (a : π.IsPadicAvatar B.ι ψ) (m : B.IsModulus false π.G S (B.P false)) :
    B.IsModulus false π₀.G (S ∪ ram π.G ψ) (B.P false) ∧
    B.IsKatz false π S (B.P false) ((B.katz false π₀ (S ∪ ram π.G ψ)).comp (LinearMap.mulLeft ℂ_[p] ψ)) := by
  have mod : B.IsModulus false π₀.G (S ∪ ram π.G ψ) (B.P false) := by
    rw [e]
    exact ⟨isFinPl_union m.finS (ram_finitePrime a), m.finT, m.P_sub, m.sub.trans Set.subset_union_left,
      m.ConjugatePlaces_subset.trans (Set.sdiff_subset_sdiff_left Set.subset_union_left)⟩
  have K := Z.isKatz _ _ h (e ▸ le) mod
  refine ⟨mod, fun f hf r hr => ?_, fun χ π' hχ t cr => ?_⟩
  · refine K.bound _ (by rw [e]; exact isFn_mul (char_of_ram a) hf Set.subset_union_left) r fun g hg => ?_
    obtain ⟨k, hk, -⟩ := alg_of a
    rw [e] at hg
    show ‖ψ g * f g‖ ≤ r
    rw [norm_mul, norm_char hk hg, one_mul]
    exact hr g hg
  · have a' := isPadicAvatar_mul_of_isTwist a t
    obtain ⟨b, v⟩ := K.val (ψ * χ) π'
      (by rw [e]; exact PadicHeckeCharacter.char_mul (char_of_ram a) (char_mono hχ Set.subset_union_left))
      (triv_twist h (t.field.trans e.symm) a') cr
    have br : π'.IsBracket (S ∪ ram π.G ψ) (B.P false) = π'.IsBracket S (B.P false) := by
      refine isBracket_ram (by rw [t.field]; exact m.finS) (by rw [t.field]; exact ram_finitePrime a) fun v ⟨i, hi, hI, ne⟩ hv => ?_
      have hp : v.char ≠ p := fun hc => hv (above_p m hc)
      obtain ⟨u, -, ra⟩ := a'.loc hp
      refine ra fun hu => ne ?_
      have := u.1 hu i (t.field ▸ hi) hI
      rwa [Pi.mul_apply, hχ.unr v hv i hi hI, mul_one] at this
    refine ⟨by rw [Form.bracket, ← br]; exact b, ?_⟩
    show B.katz false π₀ _ (ψ * χ) = _
    rw [v, Form.Val, Form.Val, Form.bracket, Form.bracket, br]

theorem unique_katz (Z : ArtinAllFieldsProofs.Z.G.KatzMeasureTheorem B) (le : π.G ≤ B.E) (h : ArtinAllFieldsProofs.Z.G.IsTriv π₀) (e : π₀.G = π.G)
    (a : π.IsPadicAvatar B.ι ψ) (m : B.IsModulus false π.G S (B.P false)) {θ θ' : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]}
    (k₁ : B.IsKatz false π S (B.P false) θ) (k₂ : B.IsKatz false π S (B.P false) θ')
    {f : GQ → ℂ_[p]} (hf : IsFn π.G S f) : θ f = θ' f := by
  obtain ⟨k, hk, hw⟩ := alg_of a
  have kmul (g x : GQ) (hx : x ∈ π.G) : k (g * x) = k g := Finset.singleton_injective (by rw [← hw, ← hw, PartialLFunctionIdentity.wt_mul g hx])
  obtain ⟨M, hM⟩ : ∃ M : ℤ, ∀ g, |k g| ≤ M := by
    have := π.G.quotient_finite_of_isOpen (Form.isOpen π)
    obtain ⟨M, hM⟩ := (Set.finite_range fun q : GQ ⧸ π.G => |k q.out|).bddAbove
    refine ⟨M, fun g => ?_⟩
    obtain ⟨x, hx⟩ := QuotientGroup.mk_out_eq_mul π.G g
    have := hM ⟨(g : GQ ⧸ π.G), rfl⟩
    simp only [hx, kmul g x x.2] at this
    exact this
  classical
  let l : GQ → ℤ := fun g => if g ∈ B.E then M else -M
  obtain ⟨μ, hμ, cμ, -⟩ := (ArtinSoluble.C.Typ.good_katz B false).exists_alg (B := B) (k := l) (w := 0)
    (fun g x hx => by
      have : g * x ∈ B.E ↔ g ∈ B.E := mul_mem_cancel_right hx
      simp only [l, this])
    (fun g => by
      have := C.Zeta.conj_mem_E B g
      by_cases hg : g ∈ B.E <;> simp [l, hg, this])
  have hμ' : C.IsAlg B π.G μ l := hμ.res le (Form.isOpen π)
  have cμ' : IsChar π.G S μ := char_mono (PadicHeckeCharacter.char_res cμ le) fun v hv => above_p m hv
  have ne : ∀ g ∈ π.G, μ g ≠ 0 := fun g hg h0 => by simpa [h0] using norm_char hμ' hg
  have K := Z.isKatz _ _ h (e ▸ le) (e ▸ m)
  have key : B.IsKatz false π₀ S (B.P false) (B.katz false π₀ S + (θ - θ').comp (LinearMap.mulLeft ℂ_[p] μ)) := by
    refine ⟨fun f hf r hr => ?_, fun ξ π' hξ t cr => ?_⟩
    · rw [e] at hf hr
      have hb : IsFn π.G S (μ * f) := isFn_mul cμ' hf subset_rfl
      have hr' : ∀ g ∈ π.G, ‖(μ * f) g‖ ≤ r := fun g hg => by
        rw [Pi.mul_apply, norm_mul, norm_char hμ' hg, one_mul]; exact hr g hg
      refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le (K.bound f (e.symm ▸ hf) r (e.symm ▸ hr)) ?_)
      show ‖θ (μ * f) - θ' (μ * f)‖ ≤ r
      rw [sub_eq_add_neg]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans
        (max_le (k₁.bound _ hb r hr') (by rw [norm_neg]; exact k₂.bound _ hb r hr'))
    · obtain ⟨b, v⟩ := K.val ξ π' hξ t cr
      obtain ⟨j, hj, -, hw'⟩ := twist_alg t
      rw [e] at hj hξ
      obtain ⟨π'', t'', -, hw''⟩ := ArtinSoluble.Z.PadicHeckeCharacter.exists_twist π (hμ'.mul hj)
      have cr'' : π''.Critical (B.type false) := fun g n hn => by
        have := cr g (j g) (by rw [hw', wt_triv B h]; simp)
        rw [hw'', hw] at hn
        simp only [Finset.image_singleton, Finset.mem_singleton, Pi.add_apply] at hn
        subst hn
        have := abs_le.1 (hM g)
        by_cases hg : g ∈ B.E <;> simp [Base.type, hg, l] at * <;> omega
      have hc := PadicHeckeCharacter.char_mul cμ' hξ
      refine ⟨b, ?_⟩
      show B.katz false π₀ S ξ + (θ (μ * ξ) - θ' (μ * ξ)) = _
      rw [(k₁.val _ π'' hc t'' cr'').2, (k₂.val _ π'' hc t'' cr'').2, sub_self, add_zero, v]
  have hg : IsFn π.G S (μ⁻¹ * f) := by
    refine isFn_mul ?_ hf subset_rfl
    exact ⟨cμ'.cont.inv₀ ne, by simp [cμ'.one], fun x hx y hy => by simp [cμ'.mul x hx y hy, mul_comm],
      fun v hv i hi hI => by simp [cμ'.unr v hv i hi hI]⟩
  have z := Z.unique _ _ h (e ▸ le) (e ▸ m) _ key _ (e.symm ▸ hg)
  simp only [LinearMap.add_apply, add_eq_left, LinearMap.comp_apply, LinearMap.sub_apply, sub_eq_zero] at z
  have eq : ∀ g ∈ π.G, (μ * (μ⁻¹ * f)) g = f g := fun g hg => by simp [mul_inv_cancel_left₀ (ne g hg)]
  have loc (η : (GQ → ℂ_[p]) →ₗ[ℂ_[p]] ℂ_[p]) (kη : B.IsKatz false π S (B.P false) η) : η (μ * (μ⁻¹ * f)) = η f := by
    have hd : IsFn π.G S (μ * (μ⁻¹ * f) - f) := by
      have z : ∀ g ∈ π.G, (μ * (μ⁻¹ * f) - f) g = 0 := fun g hg => by simp [Pi.sub_apply, eq g hg]
      exact ⟨continuousOn_const.congr z, fun g hg x hx y hy => by
        rw [z _ (mul_mem hg (mul_mem hx hy)), z _ (mul_mem hg (mul_mem hy hx))],
        fun v _ g hg i hi _ => by rw [z _ (mul_mem hg hi), z _ hg]⟩
    have := kη.bound _ hd 0 fun g hg => by simp [Pi.sub_apply, eq g hg]
    rwa [norm_le_zero_iff, map_sub, sub_eq_zero] at this
  exact (loc θ k₁).symm.trans (z.trans (loc θ' k₂))

end ArtinAllFieldsLemmas.KatzMeasureFieldExtension
