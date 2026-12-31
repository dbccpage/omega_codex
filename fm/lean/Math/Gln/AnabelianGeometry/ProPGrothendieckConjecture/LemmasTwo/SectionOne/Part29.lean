import Gln.AnabelianGeometry.ProPGrothendieckConjecture.LemmasTwo.Statements.Part01
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.InertiaAndFiniteOrbits.ArithmeticGroup

noncomputable section
namespace ProPGrothendieck.MotivicMarkedExtensions
open ProPGrothendieck.CuspidalExtension Module Multiplicative Filter Topology Function AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open AbsoluteGrothendieck.ProcyclicUniformWeights (Cyc MaxCyc)
theorem rk_holds : OnlyMarksPreserved := by
  intro p _ g n K Ω P E _ _ _ _ _ _ _ _ _ _ _ X p2 _ D _ _ _ i 𝓙 ι ci ii ⟨N, κ, cN, sN, oN, kN, aN, fN⟩ y my hy
  by_contra ny
  have : CompactSpace N := isCompact_iff_compactSpace.1 cN.isCompact
  let j : D →* N :=
    { toFun := fun d => ⟨(X.j (i d), 1), ((kN _).2 ⟨d, rfl⟩).1⟩
      map_one' := by ext <;> simp
      map_mul' := fun a b => by ext <;> simp }
  let r : N →* padicAbsGaloisGroup p := (MonoidHom.snd E (padicAbsGaloisGroup p)).comp N.subtype
  have cj : Continuous j := Continuous.subtype_mk ((X.j.continuous_toFun.comp ci).prodMk continuous_const) _
  have ij : Injective j := fun a b e => ii (X.inj (congrArg (fun z : N => z.1.1) e))
  have cr : Continuous r := continuous_snd.comp continuous_subtype_val
  have orr : IsOpen (r.range : Set (padicAbsGaloisGroup p)) := by
    convert oN using 1
    ext s
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨z.1, z.2, rfl⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨⟨z, hz⟩, rfl⟩
  have rj : r.comp j = 1 := by ext d; rfl
  have ak : ∀ e q, j (κ e q) = e * j q * e⁻¹ := fun e q => by
    apply Subtype.ext
    apply Prod.ext
    · exact aN e q
    · simp [j]
  have ik : ∀ e, r e = 1 → ∃ q, κ e = MulAut.conj q := fun e he => by
    obtain ⟨d, hd⟩ := (kN e.1).1 ⟨e.2, he⟩
    refine ⟨d, MulEquiv.ext fun x => ii (X.inj ?_)⟩
    rw [aN e x, hd]
    simp
  obtain ⟨-, -, R⟩ := MarkedSurfaceGroups.arithmeticGroup_holds p D N j κ r p2 cj ij cr orr rj ak ik 𝓙 fN
  refine R y my ny ?_
  have h1 : ∀ᶠ e : N in 𝓝 1, ∃ q : D, κ e y ∈ Cyc (q * y * q⁻¹) := by
    have t : Tendsto (Subtype.val : N → E × padicAbsGaloisGroup p) (𝓝 1) (𝓝 1) := continuous_subtype_val.tendsto' _ _ rfl
    filter_upwards [t.eventually hy] with e he
    exact he (sN e.2) (κ e) (aN e)
  obtain ⟨V, hV, oV, mV⟩ := mem_nhds_iff.1 h1
  obtain ⟨U, hU⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one oV mV
  exact ⟨U.toOpenSubgroup, fun e he _ => hV (hU he)⟩
end ProPGrothendieck.MotivicMarkedExtensions
