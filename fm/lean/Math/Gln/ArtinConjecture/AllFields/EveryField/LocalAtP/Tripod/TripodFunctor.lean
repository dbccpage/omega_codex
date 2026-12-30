import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.ComplementarySummands
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.GoodPoints
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.Tripod.RealTripod.SummandHalves
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TripodSolutions
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ Filter IsLocalRing Function
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [IsScal p O] {D : Setting p} {A : D.Cls} {n k : ℕ} {S : D.K.Lev}
  {J : Type} [Fintype J] {d : Exp J n} {H : Subgroup (𝔾 p)} {Q Z : Set (Fin n ⊕ J)} {e : Fin (k + 1) → Fin (n + 1)} {π : Equiv.Perm (Fin (n + 1))} {E : Scal O}

namespace RealTripod
variable {z : U₃ O D →ₐ[O] E.Λ} {μ : WildPrime D.K → ℤ} {X : Set (WildPrime D.K)} {R U : ArtinLocalAlgebra E.κ}

theorem const_eq {x : Tay E _ R} (pt : x.pt = z.comp (leg O D (ab D))) : x.const = figureAux (d₃ D) (Q₂ D) (ab D) (cJ z R).sol := by
  rw [Tay.const, pt]; exact isFigure_summand.map_eq (cJ z R).f

theorem cover (lev : D.IsLevel A.set S) (g : Good S (d₃ D) (RingHom.ker z)) (fr : FreeAcross (d₃ D) D.K.G S (.range (vx D 2)) (RingHom.ker z))
    (sh : Shape μ z) (wt : ∀ v ∈ X, μ v = 0) {x : Tay E _ R} {t : R} {m : Mat 1 R} {o : Lo.TriangularComponentFamily D (2 * D.b) E.κ} (pt : x.pt = z.comp (leg O D (ab D)))
    (mem : plainSolutionIdeal O 0 D.K.G S ≤ x.ker) (off : ∀ v ∉ X, o v = 0) (pa : x.sol.toPar = x.const.toPar) (xt : x.sol.t = update x.const.t ⟨2 * D.b, by omega⟩ t)
    (half : ∀ v g i j, x.sol.half v g i j = x.const.half v g i j + (o v g).map (· • m i j)) {f : R →ₐ[E.κ] U} {a b : U} (ft : f t = a * b)
    (sm : Form.Small ![a, b, 0] (pad (m.map f))) :
    ∃ o, Ok S z o X μ ∧ ∃ y : Pt S z o U, y.s = ![a, b, 0] ∧ y.m = pad (m.map f) ∧ y.jet.comp (leg O D (ab D)) = x.map f := by
  have lo := sh.loc
  have nil : IsNilpotent ![a, b, 0] := ⟨2, funext sm.s⟩
  have c : x.const.map f = figureAux (d₃ D) (Q₂ D) (ab D) (cJ z U).sol := by
    rw [← const_eq (x := x.map f) pt]
    exact congrArg ((uP O D Empty _).map x.pt).map (funext fun _ => f.commutes _ : f ∘ algebraMap E.Λ R = algebraMap E.Λ U)
  have C : ((cJ z U).comp (leg O D (vx D 2))).sol = figureAux (d₃ D) (Q₂ D) (vx D 2) (cJ z U).sol := isFig_vx_two.map_eq _
  replace pa : (x.sol.map f).toPar = (x.const.map f).toPar := congrArg (Par.map f) pa
  rw [c] at pa
  obtain ⟨y, yp, ym, pr, sp, e, yC, -⟩ := link isFigure_summand isFig_vx_two ab_bij (.inl rfl) lev z g.mem g.sep fr
    (fun q n e => let ⟨a, e⟩ := (sh.parameterEqZeroIff q).1 e; n (e ▸ sIx_mem a)) (splitAt sh) (par (un z) ![a, b, 0])
    (fun q => by rw [map_par, show U.r ∘ ![a, b, 0] = 0 from (nil.map (U.r.compLeft _)).eq_zero, par_zero sh]; rfl) (by rintro _ rfl; exact par_s sh 2)
    (x.map f) ((cJ z U).comp (leg O D (vx D 2))) pt rfl (mem.trans (RealPair.ker_map _ f))
    (fun q m => (congrArg (algebraMap E.Λ U) (RingHom.mem_ker.1 (Ideal.mem_comap.1
      (isFig_vx_two.plainSolutionIdeal_le g.mem (fun q e => (sh.parameterEqZeroIff q).2 ⟨2, e.symm⟩) (.inl rfl) m)))).trans (map_zero _))
    (by show f ∘ x.sol.t = _
        rw [xt, comp_update, show f ∘ x.const.t = (x.const.map f).t from rfl, c, figure_ab_t_eq sh (prm_cJ_sol_eq_par sh), update_tI_mul_mid sh, figureParam_par sh, ft]; rfl)
    (by rw [C, ← figureParam_C, ← prm_cJ_sol_eq_par sh]; rfl) (by rw [C]; exact (congrArg Par.w pa).symm)
  have AB : figureAux (d₃ D) (Q₂ D) (ab D) y.sol = x.sol.map f := (isFigure_summand.map_eq y.f).symm.trans (congrArg Tay.sol e)
  rw [← yp] at lo
  have pl := ((std₃.jet_iff y).1 ym).toIsPlainLocalData
  have l := loc_eq (o := o) (m := m.map f) sh pr pl.c_e sp (C ▸ yC) (AB ▸ pa) fun v g a b i k => by rw [AB, ← c, ← map_half, ← map_half, half]; simp
  have yl : y.sol.l = par (un z) ![a, b, 0] ∘ .inr := congrArg (· ∘ Sum.inr) pr
  obtain ⟨o, off, coc, l⟩ : ∃ o : Lo.TriangularComponentFamily D (2 * D.b) E.κ, (∀ v ∉ X, o v = 0) ∧ Coc z o ∧ y.sol.toLoc = loc z o ![a, b, 0] (pad (m.map f)) := by
    by_cases h : pad (m.map f) = 0
    · exact ⟨0, fun _ _ => rfl, ⟨by simp [dd], fun _ _ _ => .const 0⟩, l.trans (by simp only [h, loc, cm, tensorMatrix_zero_right])⟩
    have := sh.loc
    rw [l, yl] at pl
    exact ⟨o, off, .of_isPlLoc sh wt off ((std₃.plainSolutionIdeal_le z).1 g.mem) h (sq_of sm.m) pl, l⟩
  exact ⟨o, ⟨sh, g.smooth ok₃ lev, wt, off, coc⟩, ⟨_, _, y, nil, res_of sm.m, sq_of sm.m, yp, ym, l, yl⟩, rfl, rfl, e⟩
end RealTripod

open RealTripod in
theorem IsRatio.flat {z : U₃ O D →ₐ[O] E.Λ} {G G₂ μ} (h : IsRatio S z G G₂) (lev : D.IsLevel A.set S) (g : Good S (d₃ D) (RingHom.ker z))
    (fr : FreeAcross (d₃ D) D.K.G S (.range (vx D 2)) (RingHom.ker z)) (sh : Shape μ z) {X} (hX : ∀ v ∈ X, v ∈ DistinguishedWildPrimes D ∧ μ v = 0)
    {R} {x₁ x₂ : Tay E _ R} (t : Twin S X (z.comp (leg O D (ab D))) x₁ x₂) :
    At S 0 (z.comp (leg O D (ab D))) x₁ ∧ At S 0 (z.comp (leg O D (ab D))) x₂ ∧ G₂ R x₁ = G₂ R x₂ := by
  obtain ⟨R', x, c, o, f₁, f₂, t, ζ, ζ', y, pt, mem, ok, off, pa, xt, half, gen, ht, hζ, c₁, c₂, eζ, rfl, -, sol⟩ := t
  replace c₂ : c.map f₂ = (TwoLegCoordinates.corner t y).act (-ζ) := by rw [← c₂, Form.neg_act]
  obtain ⟨W, j, a, b, ha, hb, jt, inj, -⟩ := exists_split ⟨2, ht⟩
  obtain ⟨U, i, a', b', ha', hb', it, -, all, lift⟩ := exists_split ok.t
  obtain ⟨g₁, a₁, b₁, e₁⟩ := lift (j.comp f₁) ha hb ((congrArg (j ·.t) c₁).trans jt)
  obtain ⟨g₂, a₂, b₂, e₂⟩ := lift (j.comp f₂) ha hb ((congrArg (j ·.t) c₂).trans jt)
  have sm : Form.Small ![a', b', 0] (pad (c.m.map i)) := by
    have this (u v w x) : c.m u v * c.m w x = 0 := ok.m.le (Ideal.mul_mem_mul (Ideal.mem_sup_right (Form.mem_ent c.m u v)) (Form.mem_ent c.m w x))
    constructor <;> simp [Fin.forall_fin_succ, pad, ha', hb', ← map_mul, this]
  obtain ⟨o, k, u, us, um, ux⟩ := cover lev g fr sh (fun v m => (hX v m).2) pt mem off pa xt half it sm
  have M (g : U →ₐ[E.κ] W) : u.m.map g = pad (c.map (g.comp i)).m := by rw [um, map_pad]; rfl
  have J (g : U →ₐ[E.κ] W) : (u.map g).jet.comp (leg O D (ab D)) = x.map (g.comp i) := congrArg (Tay.map · g) ux
  have s₂ (g : U →ₐ[E.κ] W) : (u.map g).s 2 = 0 := by simp [RealTripod.Pt.map, us]
  have ge : Form.Gen (Form.pack u.s u.m) := by
    rw [us, um]
    have m (q) := Algebra.subset_adjoin (R := E.κ) (Set.mem_range_self (f := Form.pack ![a', b', 0] (pad (c.m.map i))) q)
    refine all _ (m (.inl 0)) (m (.inl 1)) (gen.ge.trans (Algebra.adjoin_le ?_))
    rintro _ (rfl | ⟨v, w, rfl⟩)
    · exact (Subalgebra.mem_comap ..).2 (it ▸ mul_mem (m (.inl 0)) (m (.inl 1)))
    · exact Algebra.subset_adjoin ⟨.inr (v.castSucc, w.castSucc), pad_castSucc ..⟩
  have sq : (-j ζ) ^ 2 = 0 := by simp [← map_pow, hζ]
  rw [← us, ← um] at sm
  obtain ⟨u₁, u₂, eq⟩ := flat_at (k.tripod h) u sm ge (f := g₁) (g := g₂) (a := a) (b := b) (y := j y) sq
    (show g₁ ∘ u.s = _ by simp [us, Form.comp_vec, Form.comp_nil, a₁, b₁]) (show g₂ ∘ u.s = _ by simp [us, Form.comp_vec, Form.comp_nil, a₂, b₂])
    ((M _).trans (by rw [e₁, Form.map_comp, c₁, Form.corner_map]; rfl))
    ((M _).trans (by rw [e₂, Form.map_comp, c₂, Form.act_map, Form.corner_map, jt, map_neg]; rfl))
  obtain ⟨as, -, ax⟩ := k.act_eq (n := ![-j ζ, 0, 0]) (u.map g₂) ⟨2, by simp [funext_iff, Fin.forall_fin_succ, ← map_pow, hζ]⟩
  have r₁ := (u.map g₁).summand sh h u₁ (s₂ _) (inj ht) (x := x.map f₁) (by rw [J, e₁]; rfl)
  have r₂ := (k.act ![-j ζ, 0, 0] (u.map g₂)).summand sh h u₂ (as ▸ s₂ _) (inj ht) (x := x₂) <| RealPair.sol_ext (RealPair.loc_comp (RealTripod.Pt.isLocal sh _) _) <| by
    rw [const_eq (x := x.map f₁) pt, RealTripod.update_one sh (prm_cJ_sol_eq_par sh)] at eζ
    have F (y : Tay E _ W) : (y.comp (leg O D (ab D))).sol = figureAux (d₃ D) (Q₂ D) (ab D) y.sol := isFigure_summand.map_eq _
    rw [F, ax, show -j ζ = j ζ' * ∏ e, tI z W e by simp [eζ, tI], fig_turn_comm sh (RealTripod.Pt.parameters_jet _) (RealTripod.Pt.loc _) (s₂ _) fun v m => (hX v m).1, ← F, J, e₂,
      RealPair.sol_map x₂, sol]
    exact (RealPair.turn_map j.toRingHom ζ' (x.map f₂).sol).symm
  exact ⟨r₁.1, r₂.1, inj ht (r₁.2.symm.trans (eq.symm.trans r₂.2))⟩

end ArtinAllFields.EF.LocalAtP.TripodSolutions
