import Gln.ArtinConjecture.SolubleLayers.LinearMethod.FixedPrimes.MainTheorem
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.FromFamilies
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.FixedPrimes.InitialFormLimit
import Gln.ArtinConjecture.SolubleLayers.Complements.LinearMethod.Assembly.FixedPrimes
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 200000
noncomputable section
namespace ArtinSoluble.L.Fix
open Fam (Forms Values)
open ArtinGalois.ReciprocityTheoremAssembly (FamilySystem IsPadicFamilySystem Cyc toReciprocityData)

section
variable {p : ℕ} [Fact p.Prime] {D D' : ArtinSoluble.R.Setting p} {n : ℕ} (C : Cyc D.F (p ^ n))

end

variable {J : ArtinGalois.Fam.Base} {Δ : Main.Data J} {B : Base J.p} (hF : Main.FamilyTheorems)
include hF

theorem imports_of {Δ D₀} {𝓦 : FamilySystem J.p} [Fam.IsIso B] [∀ i, B.Over (𝓦.D i).K.toSubgroup] (hB : B.toZ.Fits) (R : IsPadicFamilySystem Δ D₀ 𝓦) (hL : 𝓦.Laws)
    {V : Values B ⟨J.b, J.κ⟩} (hV : V.Laws) (ex : ∀ i k, ∃ Y, IsOn (R.𝓕 i k) (R.l₀ i k).eW Y ∧ IsSeed V (𝓦.Y i k) (𝓦.ρ i k) Y) :
    Nonempty (Imports B 𝓦) := by
  choose Y hY s using ex
  have mono {i} {Λ : Type} [CommRing Λ] [CA.IsCNL Λ] {Y : Forms B _ (𝓦.D i).K Λ} {H S T} (c : Carries V Y H S) (h : S ⊆ T) : Carries V Y H T :=
    ⟨c.level.trans h, fun _ _ k => c.has _ (h.trans k), fun w n => c.euler w fun m => n (h m)⟩
  have key {i' i} (h : 𝓦.le i' i) (hK : (𝓦.D i').K ≤ (𝓦.D i).K) (k) {n} (C : Cyc (𝓦.D i).F (J.p ^ n)) (cuts spl) {j}
      (β : ArtinGalois.ReciprocityTheoremAssembly.HeckeBaseChangeHom₃ (𝓦.Y i' k) (𝓦.X i k j) (𝓦.sm h k)) {X : Forms B _ (𝓦.D i).K (𝓦.X i k j).TW} (rel : X.Rel (Y i' k) β.bW fun _ => Z.Form.IsBC)
      (c : Carries V X (LimitHeckePolynomial (𝓦.X i k j)) ((𝓦.D i).pR ∪ C.Z)) :=
    haveI (T : Lev (𝓦.D i).K) : Fact (IsLevel (𝓦.D i').K.toSubgroup T.S) := ⟨(T.up hK).level⟩
    haveI q := piT_spec C (hL.ext h) cuts spl
    haveI c' : Carries V (Y i' k) (LimitHeckePolynomial (𝓦.Y i' k)) (𝓦.D i).pR := mono (s i' k).carries (Set.union_subset_union_right _ (hL.ext h).R.le)
    exists_twisted hV hK (piT_surjective C) q.2.1 q.2.2 rel c c' q.1 (fun _ h => h.1) fun S hS =>
      ((s i k).prim S (Set.subset_union_left.trans hS)).imp fun T t => ⟨t.1, primitive_up hV hK (piT_surjective C) q.2.1 q.2.2
        (seed_rel hF fIn hB R hL h (hY i k) (hY i' k)) (mono (s i k).carries Set.subset_union_left) c' (hS.trans t.1) t.2⟩
  refine ⟨fun i k => theta V (Y i k), fun i k => (s i k).carries.normRel hV, fun i k => (s i k).through, fun i k => (s i k).kolyvaginClassOriginTheta,
    fun {i' i} h hK k n C cuts spl => ?_, fun {i' i} h hK k n C cuts spl j β bc lev => ?_⟩
  · obtain ⟨t, ht⟩ := key h hK k C cuts spl _ (seed_rel hF fIn hB R hL h (hY i k) (hY i' k)) (mono (s i k).carries Set.subset_union_left)
    exact ⟨t, fun S hS => .of_eq ((ht S hS).1 (s i k).carries)⟩
  · obtain ⟨X, c, rel, o, e⟩ := desc_forms hF fIn hB R hL h hV (hY i' k) C cuts spl bc
    obtain ⟨t, ht⟩ := key h hK k C cuts spl β rel (mono c (Set.union_subset_union_right _ lev))
    exact ⟨t, fun S hS z hz φ hφ η E hE => (ht S hS).2 z hz φ hφ _
      ((Units.map ((algebraMap _ ℂ_[J.p]).comp (𝓦.cf k).O.subtype).toMonoidHom).comp η) _ (fun x hx _ => o x hx _) (e z hz η E hE _ fun _ => rfl)⟩

end ArtinSoluble.L.Fix
