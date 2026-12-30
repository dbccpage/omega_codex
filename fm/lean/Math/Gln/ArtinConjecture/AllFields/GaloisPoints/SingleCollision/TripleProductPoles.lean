import Gln.ArtinConjecture.AllFields.GaloisPoints.TurnDefs
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.GaloisPoints.SpecialLemmas
import Gln.ArtinConjecture.AllFields.GaloisPoints.Coincidences.SpecialFibre
import Gln.ArtinConjecture.AllFields.Assembly.GenericStalks
noncomputable section
namespace ArtinAllFields.Gal.Gap
open ArtinSoluble ArtinSoluble.CA IsLocalRing Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {n : ℕ} {b : Frame F} {S : F.Lev} {z y : Point (Y n b S)} {v : F.Prime}
  {i l : Fin (n + 1)} {k : Type} [Field k]

theorem rank_lt {M : Mat n k} (j : Fin n) (h : ∀ a c, j.castSucc ≤ a → c ≤ j.succ → M a c = 0) : M.rank < n := by
  let P : Matrix (Fin (n + 1)) (Finset.Iio j.castSucc ⊕ Finset.Ioi j.succ) k :=
    .fromCols (.of fun a r => if r.1 = a then 1 else 0) (.of fun a r => if a < j.castSucc then 0 else M a r)
  have : M = P * Matrix.fromRows (.of fun (r : Finset.Iio j.castSucc) c => M r c) (.of fun (r : Finset.Ioi j.succ) c => if r.1 = c then 1 else 0) := by
    rw [Matrix.fromCols_mul_fromRows]; ext a c
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.of_apply, boole_mul, mul_boole]
    rw [Finset.sum_coe_sort _ fun r => if r = a then M r c else 0,
      Finset.sum_coe_sort _ fun r => if r = c then if a < j.castSucc then 0 else M a r else 0]
    simp only [Finset.sum_ite_eq', Finset.mem_Iio, Finset.mem_Ioi]
    split_ifs <;> simp
    exact h _ _ (by order) (by order)
  rw [this]
  exact ((P.rank_mul_le_left _).trans P.rank_le_card_width).trans_lt (by simp only [Fintype.card_sum, Fintype.card_coe]; simp; omega)

theorem jordan_ne {P : GPt F n k} {j : Fin n} (h : P.Jordan v j.castSucc) (e : P.χ j.castSucc (frob v) = P.χ j.succ (frob v)) :
    (P.x (frob v)).y j.castSucc j.succ ≠ 0 ∧ (P.x (frob v)).y j.succ j.castSucc ≠ 0 := by
  unfold GPt.χ at e
  have := j.castSucc_lt_succ
  refine ⟨fun z => (rank_lt j ?_).ne (h true), fun z => (rank_lt j ?_).ne ((Matrix.rank_transpose _).trans (h false))⟩ <;>
  · intro a c x y
    obtain o | ⟨rfl | rfl, rfl | rfl⟩ : c < a ∨ (a = j.castSucc ∨ a = j.succ) ∧ (c = j.castSucc ∨ c = j.succ) := by
      simp only [Fin.ext_iff, Fin.le_def, Fin.val_succ, Fin.val_castSucc] at x y ⊢; omega
    · simp [Out, o, o.ne, o.ne']
    all_goals simp [Out, GPt.χ, e, z, this.ne, this.ne']

variable (b S i l) in
theorem ratio_spec : IsLocalHom (Y0.ratio b S i l) ∧
    ∀ g, Y0.ratio b S i l (Iwasawa.of ℤ_[p] (S.toCl g)) = Ideal.Quotient.mk _ ((upt n b S).ratio i l g) := by
  have : IsLocalHom (Ideal.Quotient.mk (I0 n b S)) := .of_surjective _ Ideal.Quotient.mk_surjective
  have hp : (p : Y0 n b S) ∈ maximalIdeal _ := by rw [Y0.p_eq]; exact zero_mem _
  have : IsLocalHom (padicIntHom p (Y0 n b S)) := ((local_hom_TFAE _).out 4 1).1 (by
    rwa [PadicInt.maximalIdeal_eq_span_p, Ideal.span_singleton_le_iff_mem, Ideal.mem_comap, map_natCast])
  have e (g) : ((Y0.chars n b S i / Y0.chars n b S l) g).1 = Ideal.Quotient.mk _ ((upt n b S).ratio i l g) := rfl
  have r (i g) : residue _ ((upt n b S).χ i g) = 1 := (Ideal.Quotient.mk_eq_one_iff_sub_mem _).2 (by
    simpa [GPt.coord, Frame.o, GPt.χ] using (isLocPt_universalPoint n b S).mem (.y g i i))
  unfold Y0.ratio
  generalize Y0.chars n b S i / Y0.chars n b S l = χ at e
  have m (g) : (χ g).1 - 1 ∈ maximalIdeal _ := by
    rw [e, ← map_one (Ideal.Quotient.mk _), ← map_sub]
    exact map_nonunit _ _ ((residue_eq_zero_iff _).1 (by simp [GPt.ratio, r]))
  have has := S.has_of_adic _ hp m (isCont_char_iff.1 (((GaloisCoincidences.cont_ratio i l).localHom (Ideal.Quotient.mk (I0 n b S))).congr fun g => (e g).symm))
    fun w a g c => Units.ext (by rw [e, GaloisCoincidences.ratio_unr ⟨w, a, c⟩]; rfl)
  have k := Top.Gen.local_ofChr hp (padicIntHom p _) (δ := S.desc χ) fun c => by rw [← S.toCl_out c, S.desc_toCl has]; exact m _
  exact ⟨k.1, fun g => by rw [← Pt.coe_chr, Fld.Lev.ev, k.2, S.desc_toCl has, e]⟩

section
variable (h0 : I0 n b S ≤ z.ker)
def val : Y0 n b S →+* z.k := Ideal.Quotient.lift _ z.f h0
theorem mem_specialFibrePrime_iff_val {f} : f ∈ z.specialFibrePrime ↔ val h0 f = 0 := SetLike.ext_iff.1 (Ideal.ker_quotient_lift z.f h0).symm f
theorem val_ratio (g) : val h0 (Y0.ratio b S i l (Iwasawa.of ℤ_[p] (S.toCl g))) = z.pt.ratio i l g := by
  rw [(ratio_spec b S i l).2]; exact z.f.map_mul ..

theorem cont_of {β : F.G → z.k} (h : letI := ((val h0).comp (Y0.ratio b S i l)).toAlgebra; IsCont S.Λ β) : IsCont (Y n b S) β := by
  have := (ratio_spec b S i l).1
  generalize Y0.ratio b S i l = r at h this
  let _ := ((val h0).comp r).toAlgebra
  have k (m : ℕ) (a) (ha : a ∈ Ring.jacobson S.Λ ^ m) : ∃ c ∈ Ring.jacobson (Y n b S) ^ m, ∀ x : z.k, a • x = c • x := by
    rw [ringJacobson_eq_maximalIdeal] at ha ⊢
    have : r a ∈ (maximalIdeal (Y n b S) ^ m).map (Ideal.Quotient.mk _) := by
      rw [Ideal.map_pow, map_maximalIdeal_of_surjective _ Ideal.Quotient.mk_surjective]
      exact Ideal.le_comap_pow r m (by rwa [maximalIdeal_comap])
    obtain ⟨c, m, e⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).1 this
    exact ⟨c, m, fun x => congrArg (val h0 · * x) e.symm⟩
  obtain ⟨N, ⟨s, rfl⟩, mem, ev⟩ := h
  have le {x : z.k} (h : x ∈ Submodule.span S.Λ (s : Set z.k)) : x ∈ Submodule.span (Y n b S) (s : Set z.k) := by
    refine Submodule.span_induction (fun _ h => Submodule.subset_span h) (zero_mem _) (fun _ _ _ _ => add_mem) (fun a x _ h => ?_) h
    obtain ⟨c, -, e⟩ := k 0 a (by simp)
    rw [e]; exact Submodule.smul_mem _ c h
  refine ⟨_, ⟨s, rfl⟩, fun g => le (mem g), fun m g => (ev m g).mono fun _ h => Submodule.smul_induction_on h (fun a ha x hx => ?_) fun _ _ => add_mem⟩
  obtain ⟨c, hc, e⟩ := k m a ha
  rw [e]; exact Submodule.smul_mem_smul hc (le hx)

include h0
theorem sep_of_apart (h : z.pt.Apart v) (ne : i ≠ l) : ∃ g ∈ Dec v, z.pt.ratio i l g ≠ 1 := by
  contrapose! ne
  exact Finset.singleton_inj.1 (h {i} {l} rfl fun g m _ => by simpa [(GaloisCoincidences.specialFibreEquations_pt h0).δ] using (GaloisCoincidences.specialFibreEquations_pt h0).ratio_eq.1 (ne g m))

theorem gap_ne (h : z.pt.Apart v) (d : Deep v) (ne : i ≠ l) : z.pt.ratio i l (frob v) - 1 ≠ 0 := fun e =>
  let ⟨g, m, n⟩ := sep_of_apart h0 h ne
  n ((GaloisCoincidences.specialFibreEquations_pt h0).ratio_eq.2 (collides_of_frob h0 d ((GaloisCoincidences.specialFibreEquations_pt h0).ratio_eq.1 (sub_eq_zero.1 e)) g m))

theorem entry_locRep {v : S.primes} (h : z.pt.Apart v) (d : Deep v.1) {a} (one : S.proj v a = 1) (j : Fin n) :
    (z.pt.x (locRep S a v)).y j.succ j.castSucc = 0 := by
  have m := Mx.locRep_mem a v
  have r : z.pt.ratio j.succ j.castSucc (locRep S a v) = 1 := by
    rw [← val_ratio h0, ← S.artin_loc (S.mem_primes.1 v.2) _ m, S.loc_place, Mx.cl_locRep, one]; simp only [map_one]
  generalize locRep S a v = g at m r
  have c : g * frob v.1 = frob v.1 * g := Subtype.ext (Place.IsDeep.commute (K := F.K) d ⟨m, g.2⟩ ⟨frob_mem v.1, (frob v.1).2⟩)
  have mul := (entry_mem_arrows h0 (i := j.succ) (l := j.castSucc) (.inr rfl)).1
  dsimp only at mul
  have e := mul g (frob v.1)
  rw [c, mul, r] at e
  have : z.pt.entry j.succ j.castSucc g = 0 := mul_left_cancel₀ (gap_ne h0 h d j.castSucc_lt_succ.ne') (by linear_combination e)
  exact (mul_eq_zero.1 this).resolve_right ((GaloisCoincidences.specialFibreEquations_pt h0).ne _ _)
end

variable (y z) in
def reg : Subring (y.k × z.k) where
  carrier := {q | ∃ s r, z.f s ≠ 0 ∧ y.f.prod z.f r = y.f.prod z.f s * q}
  zero_mem' := ⟨1, 0, by simp, by rw [map_zero, mul_zero]⟩
  one_mem' := ⟨1, 1, by simp, (mul_one _).symm⟩
  neg_mem' := fun ⟨s, r, a, e⟩ => ⟨s, -r, a, by rw [map_neg, e, mul_neg]⟩
  add_mem' := fun ⟨s, r, a, e⟩ ⟨s', r', a', e'⟩ => ⟨s * s', r * s' + r' * s, by simp [a, a'], by simp only [map_add, map_mul, e, e']; ring⟩
  mul_mem' := fun ⟨s, r, a, e⟩ ⟨s', r', a', e'⟩ => ⟨s * s', r * r', by simp [a, a'], by simp only [map_mul, e, e']; ring⟩

theorem f_mem (r) : (y.f r, z.f r) ∈ reg z y := ⟨1, r, by simp, by simp⟩
theorem val_mem (y0 : I0 n b S ≤ y.ker) (h0 : I0 n b S ≤ z.ker) (r) : (val y0 r, val h0 r) ∈ reg z y := by
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r; exact f_mem r

variable (le : y.ker ≤ z.ker)
include le

theorem inv_reg {q} (h : q ∈ reg z y) (ne : q.2 ≠ 0) : q⁻¹ ∈ reg z y ∧ q.1 ≠ 0 := by
  obtain ⟨s, r, a, e⟩ := h
  have c : z.f r ≠ 0 := (congrArg Prod.snd e).trans_ne (mul_ne_zero a ne)
  have : q.1 ≠ 0 := fun h => c (le ((congrArg Prod.fst e).trans (mul_eq_zero_of_right _ h)))
  exact ⟨⟨r, s, c, by rw [e]; ext <;> simp [this, ne]⟩, this⟩

theorem dvdOn_of (y0 : I0 n b S ≤ y.ker) {f g q u} (hq : q ∈ reg z y) (hu : u ∈ reg z y) (ne : u.2 ≠ 0) (e : val y0 f * q.1 = val y0 g * u.1) :
    z.DvdOn y f g := by
  obtain ⟨i, n⟩ := inv_reg le hu ne
  obtain ⟨s, r, a, k⟩ := mul_mem hq i
  refine ⟨s, mt (mem_specialFibrePrime_iff_val (y0.trans le)).1 a, r, (mem_specialFibrePrime_iff_val y0).2 ?_⟩
  rw [map_sub, map_mul, map_mul, show val y0 r = val y0 s * (q.1 * u.1⁻¹) from congrArg Prod.fst k]
  field_simp; rw [e]; ring

theorem triple_mem (y0 : I0 n b S ≤ y.ker) (j : Fin n) (a : S.H) {R} (hR : reg z y ≤ R) {G} (hG : G ∈ R)
    (H : ∀ w : S.primes, ¬ Wild w.1 → z.pt.ratio j.castSucc j.succ (frob w.1) - 1 = 0 → (y.pt.x (locRep S a w)).y j.succ j.castSucc = 0 ∨
      G * (y.pt.ratio j.castSucc j.succ (frob w.1) - 1, z.pt.ratio j.castSucc j.succ (frob w.1) - 1)⁻¹ ∈ R) :
    G * (y.pt.tripleAt S j a, z.pt.tripleAt S j a) ∈ R := by
  rw [GPt.tripleAt, GPt.tripleAt, prod_mk_sum, Finset.mul_sum]
  refine sum_mem fun w _ => ?_
  have H := H w
  generalize locRep S a w = g at H
  have Z := GaloisCoincidences.specialFibreEquations_pt (y0.trans le)
  have en (i l) : ((y.pt.loc w g).y i l, (z.pt.loc w g).y i l) ∈ reg z y := by simp only [Point.pt, GPt.loc_map]; exact f_mem _
  have dg (i) := hR (inv_reg le (en i i) ((Z.δ w i g).trans_ne (Z.ne _ _))).1
  dsimp only
  rw [← Prod.mk_sub_mk, mul_sub]
  refine sub_mem ?_ ?_
  · simp only [minor_zero, div_eq_mul_inv, ← Finset.prod_inv_distrib]
    rw [← Prod.mk_mul_mk, prod_mk_prod]
    exact mul_mem hG (mul_mem (by simp only [Point.pt, GPt.loc_map]; exact hR (f_mem _)) (prod_mem fun i _ => dg i))
  split_ifs with t
  · exact mul_mem hG R.zero_mem
  obtain h | h := Classical.byCases (H t) fun ne => .inr (mul_mem hG (hR (inv_reg le
    (by simpa [Point.pt, GaloisCoincidences.ratio_map] using f_mem (y := y) (z := z) ((upt n b S).ratio j.castSucc j.succ (frob w.1) - 1)) ne).1))
  · have h' : (z.pt.x g).y j.succ j.castSucc = 0 := le h
    simp only [GPt.loc, (Point.isPt _).k_tame _ t, one_unipotentConj, h, h', zero_div, zero_mul]
    exact mul_mem hG R.zero_mem
  · convert mul_mem h (mul_mem (mul_mem (hR (en j.succ j.castSucc)) (dg j.succ)) (hR (f_mem ((upt n b S).entry j.castSucc j.succ (frob w.1))))) using 1
    simp only [Point.pt, GaloisCoincidences.entry_map]
    ext <;> dsimp only [Prod.fst_mul, Prod.snd_mul, Prod.inv_mk] <;> ring

end ArtinAllFields.Gal.Gap
