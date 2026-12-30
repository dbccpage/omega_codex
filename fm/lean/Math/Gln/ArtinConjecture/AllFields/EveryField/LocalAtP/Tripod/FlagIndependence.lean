import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.LineJets.Main
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}
variable {R : ArtinLocalAlgebra E.κ} {x x' : Tay E (PlainUniversalRing O D J n) R} {P : Polynomial (𝕋 O D.K n)} {s t : 𝕋 O D.K n} {a b a' b' : PlainUniversalRing O D J n}
  (ok : d.Ok) (loc : IsLocalHom x.pt) (sm : SmoothAt (plainLocalToUniversal O D J n) (plainLocalIdeal O D d D.K.G) (plainSolutionIdeal O d D.K.G S) x.prime)
  (mem : plainSolutionIdeal O d D.K.G S ≤ x.ker) (h : IsFn S d 1 x.prime P s t a b)
include ok loc sm mem h

theorem Turns.eq (u : Turns d x x') : x.f a * x'.f b = x'.f a * x.f b := by
  obtain ⟨ι, _, Φ, N, c, nil, -, q, hN⟩ := u
  have hx : LineJets.Near S d x.pt x := ⟨rfl, loc, mem⟩
  obtain ⟨Ω, _, _, _, _, ψ, g, F, pro, -, eψ, eF, e, el⟩ := LineJets.exists_pro ok hx sm Φ
  have li : LineJets.IsLine d Φ.L Φ.l N := ⟨Φ.flag, fun v => (hN v).1, fun f c v g i k o => by
    simp [LineJets.conj_eq ok, ← map_scaledMul, ((hN v).2 g).1, ((hN v).2 g).2 i k o]⟩
  replace li := li.map ψ
  rw [← e, ← el] at li
  obtain ⟨u, k⟩ := pro.turn ok li h g
  have l (c) : LineJets.line d (fun v => (N v).map ψ) ((uP O D J n).map F) g.toRingHom c = reframe d (fun v => c • (N v).map Φ.f) x.sol := by rw [Tay.sol, eF, eψ]; rfl
  rw [k c (nil.map R.r).eq_zero x' (by rw [l, q]), k 0 (map_zero _) x (by simp only [l, zero_smul, LineJets.reframe_zero ok (hx.isPlainSolution_jet ok)])]
  ring

theorem Swaps.eq (u : Swaps d π x) (h' : IsFn S d π x.prime P s t a' b') (dom : Dom S d x.prime t) : x.f a * x.f b' = x.f a' * x.f b := by
  obtain ⟨ι, _, Φ, N, u, -, u0, par, hN⟩ := u
  have hx : LineJets.Near S d x.pt x := ⟨rfl, loc, mem⟩
  obtain ⟨Ω, _, _, _, _, ψ, g, F, pro, inj, -, eF, e, el⟩ := LineJets.exists_pro ok hx sm Φ
  have sw : LineJets.IsSwap d π Φ.L Φ.l N u := ⟨Φ.flag, fun v => (hN v).1, fun v => (hN v).2.1, fun f c e v y m i k o => LineJets.carry_of (fun y m => by
    obtain o | rfl := o
    exacts [(((hN v).2.2 y m).1 i k o).trans (by rw [m i k o, mul_zero]), ((hN v).2.2 y m).2 i]) f e m⟩
  replace sw := sw.map ψ
  rw [← e, ← el] at sw
  have ge : plainSolutionIdeal O d D.K.G S ≤ RingHom.ker F := fun a m => LineJets.sep g fun R g => let ⟨y, hy, e⟩ := pro R g; (congrFun e a).symm.trans ((hy.mem m).trans (map_zero g).symm)
  have ker : RingHom.ker F ≤ x.ker := fun a z => (congrFun eF a).trans ((congrArg g z).trans (map_zero g))
  have ne (q) : parameters₂ (uP O D J n) q ∉ RingHom.ker F := fun z => par q <| (map_eq_zero_iff ψ inj).1 <| .trans (by
    obtain j | j := q
    exacts [congrArg (·.t j) e.symm, congrFun el.symm j]) z
  have := charZero_of_injective_algebraMap (algebraMap E.κ Ω).injective
  obtain ⟨E', z, i, lz, fin, kz, ii, ez⟩ := LineJets.exists_generic ok F ge
  rw [← kz] at ge ker ne
  have le : RingHom.ker z ≤ x.prime := fun a m => by_contra fun n => (hx.unit.2 n).ne_zero (ker m)
  have mono {π a b} (h : IsFn S d π x.prime P s t a b) : IsFn S d π (RingHom.ker z) P s t a b :=
    ⟨h.monic, fun m => h.ne (le m), sat_mono le_rfl le h.eq, sat_mono le_rfl le h.root⟩
  obtain ⟨R', y, rfl, fl, con, t0⟩ := dom E' z lz fin ((fl_le_ker_iff z).2 ⟨ge, fun _ => False.elim, kz.ge sw.flag.w, fun v g i k o => kz.ge (sw.flag.tri v g i k o),
    fun v g i => (RingHom.sub_mem_ker_iff z).1 (kz.ge ((RingHom.sub_mem_ker_iff F).2 (sw.flag.chr v g i)))⟩) le ne
  obtain ⟨m, -, fl⟩ := (fl_le_ker_iff y.f).1 fl
  have r : y.sol.map R'.r = ((uP O D J n).map F).map i := congrArg (Pl.map · (uP O D J n)) (funext fun a => (y.res a).trans (ez a))
  have := LineJets.Near.swap ok ⟨rfl, lz, m⟩ (sm.mono (RingHom.ker_isPrime _) ge le) (mono h) (mono h') rfl fl
    ((congrArg (fun Q : Pl D J n _ => LineJets.IsSwap d π Q.toLoc Q.l (fun v => ((N v).map ψ).map i) (i (ψ u))) r).mpr (sw.map i))
    ((map_ne_zero_iff i ii).2 ((map_ne_zero_iff ψ inj).2 u0))
    (fun q => by rw [show parameters₂ y.sol q = y.f (parameters₂ (uP O D J n) q) by cases q <;> rfl, y.res, con]; rfl) t0
  simpa only [map_mul] using (RingHom.sub_mem_ker_iff x.f).1 (ker ((RingHom.sub_mem_ker_iff y.pt).2 this))

end ArtinAllFields.EF.LocalAtP.TripodSolutions
