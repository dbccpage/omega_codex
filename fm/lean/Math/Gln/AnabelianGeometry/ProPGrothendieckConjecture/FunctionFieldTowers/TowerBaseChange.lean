import Gln.AnabelianGeometry.ProPGrothendieckConjecture.FunctionFieldTowers.ConstantExtension.Defs

noncomputable section
namespace ProPGrothendieck
open AbsoluteGrothendieck AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions IntermediateField
variable (k k' Q : Type) [Field k] [CharZero k] [IsAlgClosed k] [Field k'] [CharZero k'] [IsAlgClosed k']
  [Group Q] [TopologicalSpace Q]

omit [CharZero k] [IsAlgClosed k] [CharZero k'] [IsAlgClosed k'] [TopologicalSpace Q] in
theorem exists_action_on_constant_extension (h2 : ConstantExtensionMap k k') (ι : k →+* k') (K U : Type) [Field K] [Algebra k K] [Field U] [Algebra k' U]
    (J : K →+* U) (hJ : Cx ι J) (af : Q →* RingAut K) (hc : ∀ d c, af d (algebraMap k K c) = algebraMap k K c) :
    ∃ bf : Q →* RingAut U, (∀ d c, bf d (algebraMap k' U c) = algebraMap k' U c) ∧ ∀ d z, J (af d z) = bf d (J z) := by
  have H : ∀ d : Q, ∃! τ' : U →+* U, (∀ z, τ' (J z) = J (af d z)) ∧ ∀ c, τ' (algebraMap k' U c) = algebraMap k' U c :=
    fun d => h2 ι K U J hJ ι K U J hJ rfl (af d).toRingHom (RingEquiv.refl k) (RingEquiv.refl k') (hc d) (fun _ => rfl)
  choose t ht hu using H
  have h1 : t 1 = RingHom.id U := (hu 1 (RingHom.id U) ⟨fun z => by simp, fun c => rfl⟩).symm
  have hm : ∀ d e, t (d * e) = (t d).comp (t e) := fun d e =>
    (hu (d * e) _ ⟨fun z => by simp [(ht d).1, (ht e).1], fun c => by simp [(ht d).2, (ht e).2]⟩).symm
  let E : Q → RingAut U := fun d => RingEquiv.ofRingHom (t d) (t d⁻¹) (by rw [← hm, mul_inv_cancel, h1])
    (by rw [← hm, inv_mul_cancel, h1])
  have hE : ∀ d z, E d z = t d z := fun _ _ => rfl
  refine ⟨MonoidHom.mk' E fun d e => RingEquiv.ext fun z => ?_, fun d c => (ht d).2 c, fun d z => ((ht d).1 z).symm⟩
  change t (d * e) z = t d (t e z)
  rw [hm]; rfl

theorem tower_constant_extension_of (h1 : ConstantExtensionExists k k') (h2 : ConstantExtensionMap k k') (h3 : ConstantExtensionFixedField k k' Q) (h4 : ConstantExtensionIntermediateField k k') (h5 : ConstantExtensionGenus k k') (h6 : FiniteOrbitsTranscendenceOne k Q)
    (h6' : FiniteOrbitsTranscendenceOne k' Q) (h7 : RationalResidueOfAlgebraic k) (h7' : RationalResidueOfAlgebraic k') (h8 : ConstantExtensionUniquePlace k k') (h9 : ConstantExtensionRamification k k' Q) : TowerConstantExtensionExists k k' Q := by
  classical
  intro ι T
  obtain ⟨U, iF, iA, J, hJ⟩ := h1 ι T.KK
  obtain ⟨bf, hb, he⟩ := exists_action_on_constant_extension k k' Q h2 ι T.KK U J hJ T.af T.lin.1
  obtain ⟨hl, hfx⟩ := h3 ι T.KK U J hJ T.af bf T.lin hb he
  have hinj : Function.Injective bf := fun d e h => T.inj (RingEquiv.ext fun z => J.injective (by rw [he, he, h]))
  obtain ⟨n, hn⟩ := T.curveCondition
  have hn' : IsFunctionFieldOfGenus k' (fx k' bf ⊤) n := by
    rw [hfx]
    obtain ⟨J', hJ', -⟩ := (h4 ι T.KK U J hJ (fx k T.af ⊤)).2
    exact h5 ι _ _ J' hJ' n hn
  obtain ⟨x, -, -, hx⟩ := (h6 T.KK T.af T.lin).2.2 n hn
  obtain ⟨y, -, -, hy⟩ := (h6' U bf hl).2.2 n hn'
  have r1 : AllPlacesRational k T.KK := h7 T.KK x hx
  have r2 : AllPlacesRational k' U := h7' U y hy
  have hP := h8 ι T.KK U J hJ r1
  choose up hup _ using hP
  have hF := h9 ι T.KK U J hJ T.af bf r1 r2 T.lin hl T.inj he
  obtain ⟨S, hS⟩ := T.ram
  have hram : ∃ S : Finset (Place k' U), ∀ (O : Place k' U) (d : Q), d ≠ 1 → ProfiniteSurfaceGroupLocal.MapsPlaceTo bf d O O →
      ∃ O0 ∈ S, ∃ f, ProfiniteSurfaceGroupLocal.MapsPlaceTo bf f O0 O := by
    refine ⟨S.image up, fun O' d hd hm => ?_⟩
    obtain ⟨O, hO⟩ := (hF d).1 O' hd hm
    obtain ⟨O0, h0, f, hf⟩ := hS O d hd (((hF d).2 O O O' O' hO hO).2 hm)
    exact ⟨up O0, Finset.mem_image_of_mem _ h0, f, ((hF f).2 O0 O (up O0) O' (hup O0) hO).1 hf⟩
  exact ⟨{ KK := U, af := bf, lin := hl, inj := hinj, curveCondition := ⟨n, hn'⟩, ram := hram }, J, ⟨hJ.cst, he, hJ.gen⟩⟩
end ProPGrothendieck
