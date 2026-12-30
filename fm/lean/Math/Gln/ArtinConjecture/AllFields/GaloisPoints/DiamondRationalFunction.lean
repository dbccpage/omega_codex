import Gln.ArtinConjecture.AllFields.GaloisPoints.TorusMap
import Gln.ArtinConjecture.AllFields.GaloisPoints.SpecialLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.SelmerMatrices.TripleProduct
noncomputable section
namespace ArtinAllFields.Gal
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S T : F.Lev} {v : F.Prime}
  {R R' : Type} [CommRing R] [CommRing R'] {a : S.H}
open Matrix
namespace Tm

theorem deep_one (hv : Deep v) {g : F.G} (hg : g ∈ Dec v) (e : cl v.D Set.univ g = 1) : (upt n b S).x g = 1 := by
  suffices ∀ K, IsNilPt b S ((upt n b S).map (Ideal.Quotient.mk K)) → ((upt n b S).x g).map (Ideal.Quotient.mk K) = 1 by
    ext i k <;> refine sub_eq_zero.1 ((Univ.good n b S).1.sep _ fun K h => Ideal.Quotient.eq.1 ?_)
    · simpa [one_apply] using congr($(this K h).y i k)
    · exact congr($(this K h).e i)
  intro K h
  obtain ⟨o, -, -, m, hm⟩ := Univ.galPExt h
  have hg : ↑g ∈ v.D := ⟨hg, g.2⟩
  rw [cl_of_mem hg] at e
  obtain ⟨x, hx, e⟩ := Subgroup.mem_sInf.1 ((QuotientGroup.eq_one_iff (N := clKer v.D Set.univ) _).1 e) (((Univ.hom h.1.1).ker.map F.G.subtype).subgroupOf v.D)
    ⟨o.preimage continuous_subtype_val, Subgroup.commutator_le.2 fun x _ y _ => by
      have : x * y = y * x := Subtype.ext (hv.commute x.2 y.2)
      rw [commutatorElement_eq_one_iff_mul_comm.2 this]; exact one_mem _, ⟨m, fun x => hm x x.2.2⟩, by simp⟩
  obtain rfl : x = g := Subtype.ext e
  exact hx

variable (P : GPt F (n + 1) R) (f : R →+* R')
def term (v : F.Prime) (g : F.G) : R := thetaAt P.col P.row P.colSplit P.rowSplit P.corner v g
theorem lastTriple_eq : P.lastTriple S a = ∑ v : S.primes, term P v (locRep S a v) := rfl

theorem t_map : (P.map f).t = f ∘ P.t := rfl
theorem map_quot (g) : (P.map f).quot g - 1 = f.mapMatrix (P.quot g - 1) := by
  rw [map_sub, _root_.map_one]; congr 1; ext; simp [GPt.quot, toMat_apply, map_wt, Fin.comp_init, t_map]

theorem term_map (h : Wild v ∨ IsUnit (P.quot (frob v) - 1).det) (g) : term (P.map f) v g = f (term P v g) := by
  have r y : (P.map f).lastRow (Matrix.map y f) = f ∘ P.lastRow y := by ext; simp [GPt.lastRow, map_wt, Fin.comp_init, t_map]
  have c g : (P.map f).col g = f ∘ P.col g := by ext; simp [GPt.col, GPt.entry]
  have s : (P.map f).colSplit v = f ∘ P.colSplit v := by
    unfold GPt.colSplit
    split_ifs with w
    · ext; simp
    rw [map_quot, c, inv_eq_right_inv (B := f.mapMatrix (P.quot (frob v) - 1)⁻¹) (by rw [← _root_.map_mul, mul_nonsing_inv _ (h.resolve_left w), _root_.map_one])]
    exact funext fun i => (f.map_mulVec _ _ i).symm
  simp [term, thetaAt, GPt.row, GPt.rowSplit, GPt.corner, t_map, ← map_unipotentInverse, r, c, s, apply_ite f, f.map_dotProduct]

theorem term_zero (f : Y (n + 1) b S →+* R) {g} (h : (upt (n + 1) b S).x g = 1) : term ((upt _ b S).map f) v g = 0 := by
  have h' : (upt (n + 1) b S).x g⁻¹ = 1 := (Univ.hom (isLocPt_universalPoint _ b S).1.1).ker.inv_mem h
  simp [term, thetaAt, GPt.row, GPt.col, GPt.entry, GPt.corner, GPt.lastRow, dotProduct, h, h', (Fin.castSucc_ne_last _).symm]

theorem term_deep (f : Y (n + 1) b S →+* R) {v : S.primes} (d : Deep v.1) (e : S.proj v a = 1) : term ((upt _ b S).map f) v (locRep S a v) = 0 :=
  term_zero f (deep_one d (Mx.locRep_mem a v) ((Mx.cl_locRep a v).trans e))

theorem term_wild (f : Y (n + 1) b S →+* R) (h0 : f ((upt _ b S).t (.last n)) = 0) {v : S.primes} (w : Wild v.1) (e : S.proj v a = 1) :
    term ((upt _ b S).map f) v (locRep S a v) = 0 := by
  let _ := f.toAlgebra
  obtain ⟨M, -, -, hb, hc, he, sp⟩ := ((isLocPt_universalPoint _ b S).1.1.map (.id _) le_rfl f fun _ => rfl).exists_arrows h0
  generalize (upt _ b S).map f = P at *
  have mb g h : P.col (g * h) = P.col g + M g *ᵥ P.col h := hb.mul g h
  have mc g h : P.row (g * h) = P.row g + M.dual g *ᵥ P.row h := hc.mem.mul g h
  have du g (x y : Fin (n + 1) → R) : (M.dual g⁻¹ *ᵥ x) ⬝ᵥ y = x ⬝ᵥ M g *ᵥ y := by simp [MatRep.dual, mulVec_transpose, dotProduct_mulVec]
  have C : IsCont (Y (n + 1) b S) (term P v) := he.cont.sub (by
    split_ifs
    exacts [hb.cont.map (dotProductBilin R (Y (n + 1) b S) (P.rowSplit v)),
      (hc.mem.cont.comp continuous_inv).map ((dotProductBilin (Y (n + 1) b S) R).flip (P.colSplit v))])
  have mul g (hg : g ∈ Dec v.1) h (hh : h ∈ Dec v.1) : term P v (g * h) = term P v g + term P v h := by
    simp only [term, thetaAt, he.mul]
    split_ifs with u
    · rw [mb, hc.split v v.2 u _ (inv_mem hg), sub_dotProduct, du, dotProduct_add]; ring
    · rw [_root_.mul_inv_rev, mc, sp v w (by simpa using u) h hh, add_dotProduct, du, dotProduct_sub]; ring
  obtain ⟨χ, H⟩ := Mx.exists_desc (isLocPt_universalPoint (n + 1) b S).p_mem Set.univ (f := fun g : v.1.D => term P v (Subgroup.inclusion inf_le_right g))
    (fun g h => mul ⟨g, g.2.2⟩ g.2.1 ⟨h, h.2.2⟩ h.2.1) (C.comp (continuous_inclusion Set.inter_subset_right)) fun _ ⟨_, h, _⟩ => (h trivial).elim
  rw [locRep, H, Function.surjInv_eq (toCl_surjective _ _), e]; simp

variable {z : Point (Y (n + 1) b S)}
variable (z a) in
def NoPole : Prop := ∀ v : S.primes, Deep v.1 → S.proj v a = 1 ∨ z.pt.Sep v

theorem det_ne (h0 : I0 _ b S ≤ z.ker) (s : z.pt.Sep v) : z.f ((upt _ b S).quot (frob v) - 1).det ≠ 0 := by
  have t := (I0_le_iff.1 h0).2
  have e : z.pt.χ (.last _) (frob v)⁻¹ * z.pt.χ (.last _) (frob v) = 1 := by
    simpa [z.isPt.one, t, triangularAlgebraMul_zero_diag, GPt.χ] using congr($(z.isPt.mul (frob v)⁻¹ (frob v)).y (.last _) (.last _)).symm
  rw [RingHom.map_det, ← map_quot, ← Point.pt, det_of_upperTriangular, Finset.prod_ne_zero_iff]
  · intro i _
    have := mul_ne_zero (left_ne_zero_of_mul_eq_one e) (s (Fin.castSucc_ne_last i)).ne_zero
    rw [mul_sub, e] at this
    simpa [GPt.quot, toMat_apply, GPt.χ] using this
  · intro i k (l : k < i)
    have : wt (Fin.init z.pt.t) i k = 0 := Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) (by simp [l, t, Fin.init])
    simp [GPt.quot, toMat_apply, this, l.ne']

theorem exists_frac (hS : S.IsDeep) (h0 : I0 _ b S ≤ z.ker) (h : NoPole a z) : ∃ s ∉ z.ker, ∃ r,
    ∀ (R : Type) [CommRing R] (f : Y (n + 1) b S →+* R), (∀ y ∉ z.ker, IsUnit (f y)) → f s * ((upt _ b S).map f).lastTriple S a = f r := by
  obtain ⟨⟨r, s⟩, e⟩ := IsLocalization.surj z.ker.primeCompl (((upt _ b S).map (algebraMap _ (Localization.AtPrime z.ker))).lastTriple (n := n) S a)
  refine ⟨s, s.2, r, fun R _ f u => ?_⟩
  obtain ⟨g, rfl⟩ : ∃ g : Localization.AtPrime z.ker →+* R, g.comp (algebraMap _ _) = f :=
    ⟨_, IsLocalization.lift_comp fun y : z.ker.primeCompl => u y y.2⟩
  rw [RingHom.comp_apply, RingHom.comp_apply, ← e, _root_.map_mul, mul_comm, lastTriple_eq, lastTriple_eq, map_sum]
  refine congrArg (· * _) (Finset.sum_congr rfl fun v _ => ?_)
  obtain w | d := hS _ (S.mem_primes.1 v.2)
  · rw [Univ.map_comp, term_map _ g (.inl w)]
  obtain e | s := h v d
  · rw [term_deep _ d e, term_deep _ d e, _root_.map_zero]
  rw [Univ.map_comp, term_map _ g (.inr ?_)]
  rw [map_quot, ← RingHom.map_det]
  exact IsLocalization.map_units (M := z.ker.primeCompl) _ ⟨_, det_ne h0 s⟩

theorem tripleAt_last (hS : S.IsDeep) (h0 : I0 _ b S ≤ z.ker) (h : NoPole a z) (ha : a ∈ S.U) : z.pt.tripleAt S (.last n) a = z.pt.lastTriple S a := by
  have := IsLocalHom.of_surjective _ (Ideal.Quotient.mk_surjective (I := I0 (n + 1) b S))
  obtain ⟨x, ⟨hx, ho⟩, -⟩ := (isLocPt_universalPoint (n + 1) b S).existsUnique_torus hS (padicIntHom p _) z.f (fun w i => z.pt.χ i (frob w)) fun w _ _ => by
    rw [← Point.pt, charpoly_of_upperTriangular]
    · simp [GPt.mat, toMat_apply, GPt.χ]
    intro i k (l : k < i)
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ ⟨k, by omega⟩) (by simp [l, (I0_le_iff.1 h0).2])) _
  refine (residue z.k).injective (.trans ?_ ((isLocPt_universalPoint _ b S).torus_last hS hx (fun j => by simpa using h0 (Ideal.subset_span (.inr ⟨j, rfl⟩)))
    (fun w m d => by simp [ho w m d, Point.pt]) ha h).2.symm)
  rw [Univ.map_comp, ← Point.pt]
  generalize residue z.k = f
  simp [GPt.tripleAt, GPt.entry, GPt.ratio, GPt.loc_map, map_minor, apply_ite f]

theorem proj_levelNormHom (l : S ≤ T) (a' : T.H) (v : S.primes) : S.proj v (T.mapH S le_rfl a') = T.proj ⟨v, primes_subset.2 l v.2⟩ a' := by
  refine T.eq_of_loc ((S.proj v).comp (T.mapH S le_rfl)) (T.proj ⟨v, _⟩) (fun w hw g hg => ?_) a'
  refine (congrArg (S.proj v) (T.levelNormHom_loc S le_rfl hw hg.2)).trans ?_
  rfl

theorem lastTriple_level (l : S ≤ T) (hT : T.IsDeep) (f : Y (n + 1) b S →+* R) {a' : T.H}
    (new : ∀ v : T.primes, v.1.place ∉ S → ∃ τ ∈ v.1.place.I, T.part {v} a' = T.loc v.1.place τ) :
    ((upt _ b S).map f).lastTriple T a' = ((upt _ b S).map f).lastTriple S (T.mapH S le_rfl a') := by
  rw [lastTriple_eq, lastTriple_eq]
  refine (Fintype.sum_of_injective (fun v : S.primes => (⟨v, primes_subset.2 l v.2⟩ : T.primes)) (fun _ _ e => Subtype.ext congr($e.1)) _ _
    (fun v h => term_zero f ?_) fun v => by rw [locRep, proj_levelNormHom l]; rfl).symm
  have m : v.1.place ∉ S := fun m => h ⟨⟨v, S.mem_primes.2 m⟩, rfl⟩
  have d := (hT _ (T.mem_primes.1 v.2)).resolve_left fun w => m (S.isLevel.pPlaces_subset w)
  obtain ⟨τ, i, e⟩ := new v m
  have e : cl v.1.D Set.univ (locRep T a' v) = cl v.1.D Set.univ τ := by
    rw [Mx.cl_locRep]; simpa [T.proj_part, T.loc_place] using congrArg (T.proj v) e
  have r := Mx.locRep_mem a' v
  generalize locRep T a' v = g at *
  by_cases t : τ ∈ v.1.D
  · refine ((Univ.hom (isLocPt_universalPoint _ b S).1.1).ker.mul_mem_cancel_right (inv_mem (show ⟨τ, t.2⟩ ∈ _ from (isLocPt_universalPoint _ b S).unr _ ⟨_, m, i⟩))).1
      (deep_one d (mul_mem r (inv_mem t.1)) ((cl_coe ((⟨g, r, g.2⟩ : v.1.D) * ⟨τ, t⟩⁻¹)).trans ?_))
    rwa [map_mul_inv, mul_inv_eq_one, ← cl_coe, ← cl_coe]
  · exact deep_one d r (e.trans (dif_neg t))

theorem sep_of_apart (h0 : I0 _ b S ≤ z.ker) (d : Deep v) (A : z.pt.Apart v) : z.pt.Sep v := fun i k ne => (sub_ne_zero.2 fun e =>
  ne (Finset.singleton_inj.1 (A _ _ rfl fun g m _ => by simpa [δ_eq_χ h0] using collides_of_frob h0 d e g m))).isUnit

theorem lastTriple_flag {f g : Y (n + 1) b S →+* R} (h0 : f ((upt _ b S).t (.last n)) = 0) {v : S.primes} (w : Wild v.1) (e : S.proj v a = 1)
    (t : ((upt _ b S).map f).t = ((upt _ b S).map g).t) (x : ((upt _ b S).map f).x = ((upt _ b S).map g).x)
    (k : ∀ u ≠ v.1, ((upt _ b S).map f).k u = ((upt _ b S).map g).k u) : ((upt _ b S).map f).lastTriple S a = ((upt _ b S).map g).lastTriple S a := by
  refine Finset.sum_congr rfl fun u _ => ?_
  obtain rfl | ne := eq_or_ne u v
  · exact (term_wild f h0 w e).trans (term_wild g ((congrFun t _).symm.trans h0) w e).symm
  unfold thetaAt GPt.colSplit GPt.rowSplit GPt.row GPt.col GPt.corner GPt.quot GPt.lastRow GPt.entry GPt.χ
  rw [t, x, k u (Subtype.coe_ne_coe.2 ne)]
end Tm

end ArtinAllFields.Gal
