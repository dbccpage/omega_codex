import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.Dictionary
import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.FlaggedSolution
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Summands.Summand
import Gln.ArtinConjecture.AllFields.GaloisPoints.PointsAndPrimes
noncomputable section
set_option autoImplicit false
set_option maxSynthPendingDepth 3
namespace ArtinAllFieldsProofs.NearDiagonalBlock
open ArtinAllFields
open ArtinSoluble ArtinSoluble.CA Gal EF RankInduction₂ Filter IsLocalRing Module
open EF.Sh.RegularPoints
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {n : ℕ} {S : D.K.Lev} {B : Type} [CommRing B] [IsCNL B]

theorem exists_block (O : Type) [CommRing O] [IsScal p O] [Algebra O B] {c : ℕ} (hc : c + 1 ≤ n) {P : Sol D.K n B} (s : IsSol S P) (dp : ∀ v ∈ S.primes, Wild v ∨ Deep v) (t : P.t = 0)
    (hp : (p : B) = 0) (m : ∀ a, P.co a ∈ maximalIdeal B) (off : ∀ v g (a b : Fin 2), a ≠ b → (P.c v g).y (sh c a) (sh c b) = 0)
    (tors : ∀ (v : WildPrime D.K) (g : Dec v.1), ↑g ∈ Tors v.1 → P.c v g = 1) :
    ∃ ψ : Y 1 (Gal.Frame.std D.K .univ) S →+* B, IsLocalHom ψ ∧ ((upt 1 _ S).map ψ).t = 0 ∧
      ∀ g, (((upt 1 _ S).map ψ).x g).y = (P.x g).y.submatrix (sh c) (sh c) := by
  have z : Summands₂.Ends c 1 P.t := fun j _ => congrFun t j
  have t' : (P.sub c 1).t = 0 := funext fun j => (Summands₂.blockParameter_eq hc P.t j).trans (congrFun t _)
  have s' := Summands₂.isSol_sub s m hc z
  have m' := Summands₂.sub_mem m hc
  let P' : Sol D.K 1 B := { P.sub c 1 with w := 0, δ := fun v g i => ((P.sub c 1).c v g).y i i }
  have one (v : WildPrime D.K) (g : Dec v.1) (k : ↑g ∈ Tors v.1) : (P.sub c 1).c v g = 1 :=
    (congrArg (submatrixElement c 1 P.t) (tors v g k)).trans (Summands₂.submatrixElement_one hc)
  have S' : IsSol S P' :=
    { s' with
      chr := fun v i => by
        refine ⟨fun g h => ?_, ((((s'.comp v).cont (.y i i)).add (.const ((1 : Mat 1 B) i i))).congr fun g => sub_add_cancel _ _), fun g k => ?_⟩
        · change ((P.sub c 1).c v (g * h)).y i i = _
          rw [(s'.comp v).mul]
          simp only [t', groupMul_y_eq_algebraMul, Gal.Det.triangularAlgebraMul_zero_apply_diag]
          rfl
        · change ((P.sub c 1).c v g).y i i = 1
          rw [one v g k]
          exact Matrix.one_apply_eq i }
  have M' : ∀ a, P'.co a ∈ maximalIdeal B := by
    rintro ((((_ | ⟨v, g, i⟩)) | j | ⟨v, g, a⟩) | ⟨g, a⟩ | ⟨v, i⟩ | ⟨v, a⟩)
    · exact zero_mem _
    · simpa [P', Sol.co, Loc.co, Par.co, ElementCoordinate.val] using m' (.loc (.c v g (.y i i)))
    · exact m' (.loc (.t j))
    · exact m' (.loc (.c v g a))
    · exact m' (.x g a)
    · exact m' (.η v i)
    · exact m' (.j v a)
  have Z : Cond.ideal O ({} : Cond D.K) P'.toLoc = ⊥ := by
    refine Ideal.span_eq_bot.2 ?_
    rintro r e
    cases e with
    | w => rfl
    | tri v g i k o => exact off v g i k fun e => by simp [e, Out] at o
    | chr v g i => exact sub_self _
    | tors v g j k => exact (congrArg (fun x : El 1 B => x.e j) (one v g k)).trans rfl
    | wt v g i h e => exact absurd e (by simp)
    | zero j k => exact k.elim
    | cut v g i k a => obtain ⟨j, hj, -⟩ := a; exact hj.elim
    | half v g i k a => exact a.elim
    | tie v g i k a => exact a.elim
    | modp a k => exact k.elim
  obtain ⟨ψ, l, e⟩ := (isLocPt_fp (O := O) (𝔠 := ({} : Cond D.K)) S' dp t' hp M' Z).exists_hom
  exact ⟨ψ, l, congrArg GPt.t e, fun g => congrArg (fun Q => (Q.x g).y) e⟩

section spots
variable {m : ℕ} {b b' : Gal.Frame D.K} (φ : Y n b S →+* B) (φ' : Y m b' S →+* B) [IsLocalHom φ] [IsLocalHom φ'] {z : Point (Y n b S)}
  {z' : Point (Y m b' S)} {i l : Fin (n + 1)} {i' l' : Fin (m + 1)}

theorem exists_spot [PComplete p B] (hz : z.ker = RingHom.ker φ) (h0 : I0 n b S ≤ z.ker) (hp : (p : B) = 0) (i l : Fin (n + 1)) :
    ∃ x : S.Λ →+* B, RingHom.ker x = z.characterRatioPrimes i l ∧ x = Pt.ofChr (padicIntHom p B) (Pt.chr x) ∧
      ∀ g, ∃ u v : Bˣ, (u : B) = φ ((upt n b S).χ i g) ∧ (v : B) = φ ((upt n b S).χ l g) ∧
        x (Iwasawa.of ℤ_[p] (S.toCl g)) = (u / v : Bˣ) := by
  have k : I0 n b S ≤ RingHom.ker φ := hz ▸ h0
  let L : Y0 n b S →+* B := Ideal.Quotient.lift _ φ k
  have of_eq (g) : (L.comp (S.ev (Y0.chars n b S i / Y0.chars n b S l))) (Iwasawa.of ℤ_[p] (S.toCl g)) =
      (Units.map L.toMonoidHom (Y0.chars n b S i g) / Units.map L.toMonoidHom (Y0.chars n b S l g) : Bˣ) := by
    rw [RingHom.comp_apply, ArtinAllFieldsProofs.TripleLevelChange.ev_of, ← map_div]
    rfl
  have mem (a g) : φ ((upt n b S).χ a g) - 1 ∈ maximalIdeal B := by
    rw [← map_one φ, ← map_sub]
    exact map_nonunit φ _ (by simpa [GPt.coord, Gal.Frame.o, GPt.χ] using (isLocPt_universalPoint n b S).mem (.y g a a))
  refine ⟨L.comp (S.ev (Y0.chars n b S i / Y0.chars n b S l)), ?_, ?_, fun g => ⟨_, _, rfl, rfl, of_eq g⟩⟩
  · rw [Point.characterRatioPrimes, ← RingHom.comap_ker]
    exact congrArg (Ideal.comap _) ((Ideal.ker_quotient_lift _ k).trans (congrArg (Ideal.map _) hz.symm))
  · have sm : Pt.Small p (Pt.chr (L.comp (S.ev (Y0.chars n b S i / Y0.chars n b S l)) : Pt ℤ_[p] S.LevelClassGroup B)) :=
      ⟨maximalIdeal B, inferInstance, by rw [hp]; exact zero_mem _, fun a => by
        obtain ⟨g, rfl⟩ := toCl_surjective _ _ a
        rw [Pt.coe_chr]
        change L.comp _ (Iwasawa.of ℤ_[p] (S.toCl g)) - 1 ∈ _
        rw [of_eq]
        exact ArtinAllFieldsProofs.TripleLevelChange.units_div_sub_one (mem i g) (mem l g)⟩
    exact (Pt.ofChr_chr _ sm).symm.trans (congrArg (fun f => Pt.ofChr f _) (padicIntHom_unique _))

theorem spots_eq [PComplete p B] (hz : z.ker = RingHom.ker φ) (hz' : z'.ker = RingHom.ker φ') (h0 : I0 n b S ≤ z.ker) (h0' : I0 m b' S ≤ z'.ker)
    (hp : (p : B) = 0) (ei : ∀ g, φ ((upt n b S).χ i g) = φ' ((upt m b' S).χ i' g))
    (el : ∀ g, φ ((upt n b S).χ l g) = φ' ((upt m b' S).χ l' g)) : z.characterRatioPrimes i l = z'.characterRatioPrimes i' l' := by
  obtain ⟨x, k, e, c⟩ := exists_spot φ hz h0 hp i l
  obtain ⟨x', k', e', c'⟩ := exists_spot φ' hz' h0' hp i' l'
  rw [← k, ← k', e, e']
  congr 2
  ext a
  obtain ⟨g, rfl⟩ := toCl_surjective _ _ a
  obtain ⟨u, v, hu, hv, hg⟩ := c g
  obtain ⟨u', v', hu', hv', hg'⟩ := c' g
  obtain rfl : u = u' := Units.ext (hu.trans ((ei g).trans hu'.symm))
  obtain rfl : v = v' := Units.ext (hv.trans ((el g).trans hv'.symm))
  simp only [Pt.coe_chr]
  exact hg.trans hg'.symm

end spots

theorem spans_sub {k : Type} [Field k] {c : ℕ} (hc : c + 1 ≤ n) {Q : GPt D.K n k} {Q' : GPt D.K 1 k} (h : Q.Spans)
    (e : ∀ g, (Q'.x g).y = (Q.x g).y.submatrix (sh c) (sh c)) : Q'.Spans := by
  have inj := Summands₂.sh_inj (k := 1) hc
  let f : Mat n k →ₗ[k] Mat 1 k := { toFun := fun y => y.submatrix (sh c) (sh c), map_add' := fun _ _ => rfl, map_smul' := fun _ _ => rfl }
  have surj : Function.Surjective f := fun y =>
    ⟨Matrix.of (Function.extend (sh c) (fun a => Function.extend (sh c) (y a) 0) 0),
      Matrix.ext fun a a' => by
        change Function.extend (sh c) (fun a => Function.extend (sh c) (y a) 0) 0 (sh c a) (sh c a') = _
        rw [inj.extend_apply, inj.extend_apply]⟩
  unfold GPt.Spans at h ⊢
  rw [eq_top_iff, ← LinearMap.range_eq_top.2 surj, ← Submodule.map_top, ← h, Submodule.map_span, Set.image_image]
  exact Submodule.span_mono (by rintro _ ⟨g, hg, rfl⟩; exact ⟨g, hg, e g⟩)

end ArtinAllFieldsProofs.NearDiagonalBlock
