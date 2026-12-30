import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GenericTwists.Line
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.GreenLemma.Model
import Gln.ArtinConjecture.AllFields.EveryField.Automorphy.TrivialZeros.MeasureRatio.SimpleRoot
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TrivialZeros₂
open ArtinSoluble Gal RankInduction₂ Filter Topology
open ArtinSoluble.L (PField Chars Emb cmType)
open ArtinSoluble.L.Blk (weilToGalois recip)
open MC (𝕆)
open scoped Classical Matrix TensorProduct MC An
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {C : Companions₂.CompleteFieldOverPadicComplex p} [CharZero C] [Algebra O C]
  {N : Num O C} {k : Kind O D} {u : DistinguishedWildPrimes D} {n : ℕ} {R : ArtinLocalAlgebra N.E.κ} {B : Bases O A} {𝔜 : Chain O A} {𝔈 : L.Loc.Curve p}

namespace GenericTwists
variable {E : Scal O} {R : ArtinLocalAlgebra E.κ}
theorem thin {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} {q : TamePrime D.K} {α} (h : (((uP O D Empty n).map (z.comp (toK O D Empty n))).mat (frob q.1)).charpoly.rootMultiplicity α = 1) :
    (NearRatio.xQ q z).IsRoot (α - 1) ∧ NearRatio.Thin (NearRatio.xQ q z) α := by
  rw [← NearRatio.xQ_comp_toK, NearRatio.xQ_eq_map_dat_Q, Summands₂.Q_dat]
  generalize ((uP O D Empty n).map (z.comp (toK O D Empty n))).mat (frob q.1) = M at *
  have r := (Polynomial.rootMultiplicity_pos M.charpoly_monic.ne_zero).1 (h ▸ one_pos)
  have d := mt (Polynomial.one_lt_rootMultiplicity_iff_isRoot M.charpoly_monic.ne_zero).2 h.not_gt
  rw [← map_one (Matrix.scalar _), Matrix.charpoly_sub_scalar]
  exact ⟨by simpa using r, by simpa [NearRatio.Thin, Polynomial.derivative_comp] using d⟩

theorem delta_comp_toK (x : Tay E (PlainUniversalRingEmpty O D n) R) : (x.comp (toK O D Empty n)).sol.δ = x.sol.δ ∧ (x.comp (toK O D Empty n)).const.δ = x.const.δ := by
  rw [Tay.sol, Tay.const, Tay.comp_f, Tay.comp_pt, NearRatio.map_comp_toK, NearRatio.map_comp_toK]; exact ⟨rfl, rfl⟩

theorem isUnit_δ (x : Tay E (PlainUniversalRingEmpty O D n) R) (v g i) : IsUnit (x.sol.δ v g i) :=
  have k (a) : IsUnit (1 + Ser.X O a : PlainUniversalRingEmpty O D n) := by simpa using IsLocalRing.isUnit_one_sub_self_of_mem_nonunits _ (neg_mem (Ser.X_mem (O := O) a))
  (k (.inl (.loc (.par (.δ v g i))))).map x.f
end GenericTwists

theorem mem_Γ {ζ : OrdinaryEigenvalueData 𝔜} {σ : Site ζ.toKind u} {P : Pt S N B} {i b V m r z' τ η} {c : Test σ P i b} {a : CommonLineData N σ} {x : Tay N.E _ R} (ok : Ok C ζ.toKind)
    (jet : IsJet σ P i x η) (aim : GreenLemma.IsJetTarget S a) (via : a.Via P) (on : a.MatchesLineData τ) (fit : a.Fits P τ r)
    (h : x.sol.δ u = x.const.δ u ∧ ζ.Spanned (E := N.E) S B V m r P.z z' x ∨ ζ.Agrees (E := N.E) S B V m r P.z x)
    (nr : ¬ IsRoot (E := N.E) τ.q ((z'.comp (subSolutionHom O D _ D.N (2 * D.b))).comp (plainDataHom O D _)) a.α)
    (ord : OrdGood 𝔈 ζ c a τ z') (crit : CritGood 𝔈 ζ V c a τ m) : OrdinaryEigenvalueData.CoordinatesMem (c.𝓡 𝔈) (a.Γ τ x η) := by
  have : Fact (7 ≤ p) := ⟨D.B.seven_le⟩
  obtain ⟨rt, thin⟩ := GenericTwists.thin (E := N.E) (z := P.a) (MeasureRatio.simple_root (𝔜 := 𝔜) via on).1
  obtain ⟨I, hI, crit⟩ := crit
  obtain ⟨δ, sp⟩ | ⟨le, δ, θ, cr, ag⟩ := h
  · obtain rfl : η = 1 := MonoidHom.ext <| σ.𝒯.onto.forall.2 fun s => (GenericTwists.isUnit_δ x u _ i).mul_eq_right.1 ((jet.eq s).trans (congrFun₂ δ _ i).symm)
    obtain ⟨J, hJ, ord⟩ := ord
    obtain ⟨K, hK, k⟩ := (Eventually.and fit (inter_mem hI hJ)).exists_mem
    have good {n R I θ} {y : Tay N.E (PlainUniversalRingEmpty O D n) R} (g : a.Good 𝔈 τ c I y 1 θ) (l : K ⊆ I) :
        OrdinaryEigenvalueData.GoodAt τ (fun χ : K => a.tw τ.T χ.1) ((c.𝓡 𝔈).map (LinearMap.funLeft _ _ Subtype.val)) y a.α θ :=
      ⟨fun χ => a.ratio τ 1 θ (y.sol.dat.Q τ.q) χ, fun l => ⟨_, g.mem l, rfl⟩, fun χ => ⟨g.unit _ (l χ.2), (GenericTwists.ratio_one ..).symm⟩⟩
    intro l
    obtain ⟨F, m, e⟩ := sp τ a.α K (fun χ => a.tw τ.T χ.1) _ (fun χ => (k _ χ.2).1) rt nr (fun y h e ab d => good (ord y h e ab d) fun χ m => (k χ m).2.2)
      (fun y e le d θ cr => good (crit y 1 θ (by rw [e, jet.pt]) le (fun v _ => congrFun d v) (.const 1)
        (fun s => (one_mul _).trans (congrFun₃ d _ _ _)) cr) fun χ m => (k χ m).2.1) l
    exact GenericTwists.mem_congr m (mem_of_superset hK fun χ m => (congrFun e ⟨χ, m⟩).trans (by rw [CommonLineData.Γ, GenericTwists.ratio_one]; rfl))
  obtain ⟨M⟩ := GreenLemma.nonempty_mod ok jet aim via
  obtain ⟨d, d'⟩ := GenericTwists.delta_comp_toK x
  obtain ⟨mθ, -, mem⟩ := crit (x.comp (toK O D Empty _)) η θ (by rw [Tay.comp_pt, jet.pt]) (fun _ m => le (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ m)))
    (by rwa [d, d']) jet.cont (fun s => (congrArg _ (congrFun₃ d u _ i)).trans ((jet.eq s).trans (congrFun₃ d' u _ i).symm)) cr
  have sm := map_nonunit M.res _ (M.ψ_one (.ofAdd (if ζ.dual then 1 else -1)))
  rw [M.res.map_sub, M.ψ_res, M.res.map_one] at sm
  rw [← jet.pt] at rt thin
  have s : Simple (NearRatio.xQ τ.q x.f) a.α := NearRatio.simple x sm rt thin
  rw [Tay.sol, ← NearRatio.xQ_eq_map_dat_Q, Tay.comp_f, NearRatio.xQ_comp_toK] at mem
  rw [NearRatio.xQ_eq_map_dat_Q, Summands₂.Q_dat] at mem s
  have mΞ : IsMeas (ζ.KuriharaMeasure τ.T' x.sol.mat) := GenericTwists.isMeas_Xi (E := N.E) (B := M.B) ⟨M.i, M.comm⟩
    (.mono ⟨M.isRep.mono (le_sup_right.trans τ.le.le : S ≤ _), M.y_one, τ.ne⟩ τ.le'.le) M.y_eq
  refine fun l => GenericTwists.mem_congr (mem l) ((GenericTwists.ratio_eq on aim.φ s mθ mΞ jet.cont fun g => by rw [← M.η_eq, M.res_eq, M.η_one]; rfl).mp (Eventually.mono fit fun χ f h => ?_))
  have := ag τ _ a.α f.1 f.2 (by rwa [jet.pt] at rt)
  rw [Line.Has, Summands₂.Q_dat] at this
  rw [h this.1 this.2]; rfl

end ArtinAllFields.EF.LocalAtP.TrivialZeros₂
