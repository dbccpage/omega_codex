import Gln.ArtinConjecture.AllFields.EveryField.Compressions.JetComparison.Neighbourhoods
noncomputable section
namespace ArtinAllFields.EF.Rat.JetComparison
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open Pat (OO)
open LocalAtP.NearRatio (xQ xQ_eq_map_dat_Q xQ_comp_toK map_tQ_eq)
open scoped Classical TensorProduct ArtinAllFields.EF.LocalAtP.NearRatio
variable {p : ℕ} [Fact p.Prime] {W : Type} [CommRing W] [IsScal p W] [Algebra ℤ_[p] W] [Algebra (ArtinSoluble.L.Op.Witt p) W] {D : Setting p} {A : D.Cls} {n b m : ℕ}
  {S : D.K.Lev} {X : Ctx W A} {E : LocalAtP.Scal (OO W)} (𝔷 : MC.OperatorMeasure X.𝔱.𝔫) (k : Kind (OO W) D)

def FaceAt (b m b' : ℕ) (a : X.OperatorForm n S) (a' : X.OperatorForm (n + n + 1) S) (z : PlainUniversalRingEmpty (OO W) D (n + n + 1) →ₐ[OO W] E.Λ) : Prop :=
  ∀ (τ : Line k S) (χ α), Prim k τ.T' → Line.IsSmall χ → τ.Fits χ z α → LocalAtP.IsRoot τ.q ((z.comp (subSolutionHom _ D _ 0 n)).comp (plainDataHom _ D n)) α →
    ∀ (R) (x : Tay E _ R), X.JetAt b' m z x S → x.sol.t ⟨n, by omega⟩ = 0 → X.HasUnitDerivative 𝔷 τ χ a' x α →
    ∀ y, y = (if b' = b then x.comp (subSolutionHom _ D _ 0 n) else (x.comp (subSolutionHom _ D _ 0 n)).comp (noW _ D n)) → onC X.V S m n b ≤ y.ker →
    X.ratio 𝔷 τ χ a' x α = X.ratio 𝔷 τ χ a y α

structure SegmentFormTriple (b m : ℕ) (a : X.OperatorForm n S) (a₁ a₂ : X.OperatorForm (n + n + 1) S) (z : PlainUniversalRingEmpty (OO W) D (n + n + 1) →ₐ[OO W] E.Λ) : Prop where
  t : z ((uP _ D Empty _).t ⟨n, by omega⟩) = 0
  admissibleNeighbourhood₂ : AdmissibleNeighbourhood 𝔷 k b m a (z.comp (subSolutionHom _ D _ 0 n))
  admissible_fst : AdmissibleNeighbourhood 𝔷 k b m a₁ z
  admissible_snd : AdmissibleNeighbourhood 𝔷 k (n + 1 + b) m a₂ z
  ord : ∀ {R} (x : Tay E _ R), x.pt = z.comp (toK _ D Empty _) → onC X.V S 1 _ b ⊔ onC X.V S 1 _ (n + 1 + b) ≤ x.ker →
    ∀ T ∈ X.polys _ S, x.f (a₂ T) * x.f (a₁ 1) = x.f (a₁ T) * x.f (a₂ 1)
  face₁ : FaceAt 𝔷 k b m b a a₁ z
  face₂ : FaceAt 𝔷 k b m (n + 1 + b) a a₂ z
  swap : let P := uP (OO W) D Unit (n + n + 1)
    ∀ (R) (x : Tay E (PlainUniversalRing (OO W) D Unit (n + n + 1)) R), x.pt.comp ((P.toChain 0).hom _) = z.comp (toK _ D Empty _) → IsNilpotent (x.sol.l ()) →
    turnPairClosureIdeal X.V S m n b ≤ x.ker → ∀ T ∈ X.Z _ S, Ctx.value a₂ (x.comp ((P.turn (P.l ())).hom _)) T = Ctx.value a₁ (x.comp ((P.toChain 0).hom _)) T

variable {k} (τ : Line k S) (χ : τ.T.LevelClassGroup →* (OO W)ˣ) (a : ∀ n, ℕ → X.OperatorForm n S)
def fn : Line.Fun (OO W) D := fun n b _ _ x => gr τ χ (vl (a n b 1) (a n b ∘ X.letter n S 𝔷 τ.T') x) x.sol.toSol
variable {𝔷 τ χ a} {α : E.Λ}

theorem near_sixPartsOrZero (ok : X.Ok) (s : IsSeg D 0 n b) (pos : 0 < m) (bd : X.Bounded 𝔷 k) (main : X.Main 𝔷 k) : ∀ᶠ S in high A, Spot b S (X.B.Z 0 n b S) X ∧
    ∀ {a : X.OperatorForm n S} {a₁ a₂}, X.Free b m a → X.FormAt b m (X.B.Z 0 n b S) a₁ → X.FormAt (n + 1 + b) m (X.B.Z 0 n b S) a₂ → X.Face b m 𝔷 k b a a₁ →
      X.Face b m 𝔷 k (n + 1 + b) a a₂ → X.Swaps b m a₁ a₂ → Rat.Near (X.B.Z 0 n b S) fun _ z => SegmentFormTriple 𝔷 k b m a a₁ a₂ z := by
  filter_upwards [ok.smooth s, spot ok (Lo.par_blk (n := n) (b := b)) (@fun _ => Lo.blk_core), spot ok (isPar_z s) (@fun _ => Lo.z_core), eventually_near_fair ok s pos bd main,
    eventually_near_fair ok (seg_left s) pos bd main, eventually_near_fair ok (seg_right s) pos bd main, near_two ok (seg_left s) pos (seg_right s), high_le (X.B.sub_Z s),
    high_le (Lo.eventually_far_un (X.B.isBase 0 (n + n + 1)))] with S sm P Z F F₁ F₂ two sub (U : Lo.IsUnobstructedBasePoint _ _ _)
  have h₁ : Spot b S (X.B.Z 0 n b S) X := Z (sm.2 _ (by simp))
  have h₂ : Spot (n + 1 + b) S (X.B.Z 0 n b S) X := Z (sm.2 _ (by simp))
  have q := h₁.prime
  exact ⟨h₁, fun f f₁ f₂ c₁ c₂ sw => near_mono (near_and q (near_comap (subSolutionHom _ D _ 0 n) sub (F (P sm.1) (f.imp fun _ h => h.1))) (near_and q (F₁ h₁ f₁)
    (near_and q (F₂ h₂ f₂) (near_and q (two h₁ h₂ f₁ f₂) (near_and q c₁ (near_and q c₂ sw)))))) fun E z _ l ⟨a, b, c, d, e, f, g⟩ =>
    ⟨l (((U.isLocus (isPar_z s) (Lo.z_core.trans U.core)).t_mem _).2 rfl), a, b, c, d, e, f, g⟩⟩

theorem pt_sub {R} {x : Tay E _ R} {z : PlainUniversalRingEmpty (OO W) D (n + n + 1) →ₐ[OO W] E.Λ} (e : x.pt = z.comp (toK _ D Empty _)) :
    (x.comp (subSolutionHom _ D _ 0 n)).pt = (z.comp (subSolutionHom _ D _ 0 n)).comp (toK _ D Empty n) := by
  rw [Tay.comp_pt, e, AlgHom.comp_assoc, LocalAtP.NearRatio.toK_comp_subSolutionHom (by omega), AlgHom.comp_assoc]

variable (pr : Prim k τ.T') (sm : Line.IsSmall χ)
include pr sm

namespace AdmissibleNeighbourhood
variable {z : PlainUniversalRingEmpty (OO W) D n →ₐ[OO W] E.Λ} (h : AdmissibleNeighbourhood 𝔷 k b m (a n b) z) (fit : τ.Fits χ z α)
include h fit

theorem reg : (τ.toRatio χ (fn 𝔷 τ χ a)).Reg X.V S m b z α := by
  refine ⟨fun f x e l => (h.good pr sm fit).gr_map e l f, fun f x y e e' l r => ?_⟩
  subst e
  have := h.loc
  have : IsLocalHom y.pt := e' ▸ this
  have : IsLocalHom (x.map f).pt := h.loc
  rw [le_inf_iff] at l
  exact (congrArg (τ.Γ χ · α) (mat_eq (x := x.map f) h.big ((RealPair.std_zero_F.jet_iff _).1 (l.1.trans (RealPair.ker_map x f))) ((RealPair.std_zero_F.jet_iff y).1 l.2) r)).trans
    (Line.Γ_map sm l.1 fit f)

theorem closed (anti : Antitone X.V) : (τ.toRatio χ (fn 𝔷 τ χ a)).Closed X.V S m b (X.B.P 0 n b S) z α := by
  rintro j le ⟨E', R', y, loc, e, sp, ag⟩ R x rfl l
  refine ((h.good pr sm fit).closed (x := x.comp (toK _ D Empty n)) rfl (x' := y.comp (toK _ D Empty n))
    (fun r m => e.ge (Ideal.subset_span ⟨1, h.ne, Ideal.mul_mem_left _ _ (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ (onC_le anti le m)))⟩))
    (fun _ m => l (e.le m)) (LocalAtP.NearRatio.loc_comp loc _) ?_ ?_).trans (congrArg (τ.Γ χ · α) (mat_toK x.f)) <;> rw [Tay.comp_pt, xQ_comp_toK]
  · exact sp
  · exact fun α r => (ag α r).trans (congrArg (τ.Γ χ · α) (mat_toK y.f).symm)
end AdmissibleNeighbourhood

namespace SegmentFormTriple
variable {z : PlainUniversalRingEmpty (OO W) D (n + n + 1) →ₐ[OO W] E.Λ} (h : SegmentFormTriple 𝔷 k b m (a n b) (a _ b) (a _ (n + 1 + b)) z) (fit : τ.Fits χ z α)
  (r : LocalAtP.IsRoot τ.q ((z.comp (subSolutionHom _ D _ 0 n)).comp (plainDataHom _ D n)) α)
include h fit r

omit pr in
theorem fits : τ.Fits χ (z.comp (subSolutionHom _ D _ 0 n)) α :=
  have : IsLocalHom (Lo.cj E.pt z).pt := h.admissible_fst.loc
  (Line.Γ_sub (x := Lo.cj E.pt z) sm ((le_sup_left.trans h.admissible_fst.flag).trans (Lo.ker_le_cj_ker z)) fit ⟨n, by omega⟩ (Lo.ker_le_cj_ker (R := E.pt) z h.t) r).1

theorem rootInFirstSummand_and_closed (anti : Antitone X.V) (pos : 0 < m) : (τ.toRatio χ (fn 𝔷 τ χ a)).RootInFirstSummand X.V S m b z α ∧
    ∀ b' ∈ [b, n + 1 + b], (τ.toRatio χ (fn 𝔷 τ χ a)).Closed X.V S m b' (X.B.P 0 _ b' S) z α := by
  have f := h.fits sm fit r
  have g := h.admissibleNeighbourhood₂.good pr sm f
  have g₁ := h.admissible_fst.good pr sm fit
  have g₂ := h.admissible_snd.good pr sm fit
  refine ⟨⟨h.admissibleNeighbourhood₂.reg pr sm f, h.admissible_fst.reg pr sm fit, h.admissible_snd.reg pr sm fit, fun x e l => ?_, fun x e l t => ?_, fun x e l t l' => ?_, fun x e l t => ?_,
    fun x e nil l => ?_⟩, List.forall_mem_cons.2 ⟨h.admissible_fst.closed pr sm fit anti, List.forall_mem_singleton.2 (h.admissible_snd.closed pr sm fit anti)⟩⟩
  · exact gr_congr (funext fun c => (frac_eq ((unit_iff x).2 (e ▸ g₂.one)) ((unit_iff x).2 (e ▸ g₁.one))).2 (h.ord x e l _ (mem_polys (h.admissible_fst.letter τ pr c)))) rfl
  · have l' := onC_sub h.admissibleNeighbourhood₂.seg.le (by omega) x (e ▸ g₁.loc) l t
    exact (g₁.gr_eq e l).trans ((h.face₁ τ χ α pr sm fit r _ x ⟨e, l⟩ t (g₁.sure e l).1.2 _ (if_pos rfl).symm l').trans (g.gr_eq (pt_sub e) l').symm)
  · replace l' := (onC_le anti pos).trans l'
    refine (g₂.gr_eq e l).trans ((h.face₂ τ χ α pr sm fit r _ x ⟨e, l⟩ t (g₂.sure e l).1.2 _ (if_neg (by omega)).symm l').trans (g.gr_eq ?_ l').symm)
    rw [Tay.comp_pt, pt_sub e]
    exact comp_forgetW_eq_self g.loc (JetLifting.pall_le_comap_toK h.admissibleNeighbourhood₂.flag (Ideal.mem_sup_right (Ideal.subset_span .w)))
  · subst e
    have := h.admissible_fst.loc
    exact (Line.Γ_sub sm l fit ⟨n, by omega⟩ t r).2
  · exact gr_congr (funext fun c => h.swap _ x e nil l _ (h.admissible_fst.letter τ pr c)) (mat_turn x)
end SegmentFormTriple

theorem sound (anti : Antitone X.V) (pos : 0 < m) (s : Spot b S (X.B.Z 0 n b S) X) (sub : (X.B.Z 0 n b S).comap (subSolutionHom _ D _ 0 n) = X.B.P 0 n b S)
    (h : Rat.Near (X.B.Z 0 n b S) fun _ z => SegmentFormTriple 𝔷 k b m (a n b) (a _ b) (a _ (n + 1 + b)) z)
    (fit : ∀ (E : LocalAtP.Scal (OO W)) (z : _ →ₐ[OO W] E.Λ) (α), IsLocalHom z → z.Finite → RingHom.ker z = X.B.Z 0 n b S →
      LocalAtP.IsRoot τ.q ((z.comp (subSolutionHom _ D _ 0 n)).comp (plainDataHom _ D n)) α → τ.Fits χ z α) : (τ.toRatio χ (fn 𝔷 τ χ a)).Sound X.V S m b X.B n := by
  obtain ⟨f, ne, h⟩ := h
  refine ⟨?_, fun z α loc fin e r => (h _ z loc e.ge fun m => ne (e.le m)).rootInFirstSummand_and_closed pr sm (fit _ z α loc fin e r) r anti pos⟩
  have := s.prime
  have := (RealPair.std_zero_F (n := n + n + 1)).isCNL_quotient_plainSolutionIdeal₂ (O := OO W) (S := S)
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective (le_sup_left.trans s.flag))
  obtain ⟨E, z, loc, e, fin, sp⟩ := exists_scal s.char (distinguished₂ τ.q (subSolutionHom (OO W) D (n + n + 1) 0 n)).monic
  replace h := h E z loc e.ge fun m => ne (e.le m)
  replace fit (α r) := h.fits sm (fit E z α loc fin e r) r
  have F := h.admissibleNeighbourhood₂
  generalize subSolutionHom (OO W) D (n + n + 1) 0 n = φ at fit F sp sub
  rw [map_tQ_eq τ.q (f' := (z.comp φ).comp (plainDataHom _ D n)) _ fun _ => rfl] at sp
  refine ⟨E, E.pt, Lo.cj _ (z.comp φ), F.loc, ?_, sp, fun α r => ?_⟩
  · rw [← sub, ← e]; exact le_antisymm (fun _ m => pt_zero _ m) (Lo.ker_le_cj_ker (z.comp φ))
  exact ((F.good pr sm (fit α r)).gr_eq (x := (Lo.cj E.pt (z.comp φ)).comp (toK _ D Empty n)) rfl fun _ m => Lo.ker_le_cj_ker (z.comp φ) (F.mem m)).trans
    ((F.main pr sm (fit α r) _ rfl).trans (congrArg (τ.Γ (R := E.pt) χ · α) (mat_toK (Lo.cj E.pt (z.comp φ)).f)))

end ArtinAllFields.EF.Rat.JetComparison
