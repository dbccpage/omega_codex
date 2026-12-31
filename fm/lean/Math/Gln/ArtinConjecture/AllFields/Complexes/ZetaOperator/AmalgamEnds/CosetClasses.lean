import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamEnds.AdelicLatticeIndex
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.AmalgamBasic
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic
import Gln.ArtinConjecture.AllFields.Chains.CapProduct
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.Edge
open Matrix Ch ArtinAllFields.Cx Lc AmalgamFibre Topology Filter
open ArtinSoluble.Z.K (cob_map cob_zero prism cob_prism prism_mem)
open Kron (pt)
variable {p n : ℕ} [Fact p.Prime] {K R : Type} [Field K] [NumberField K] [CommRing R] [Algebra ℤ_[p] R] {X : Side p K} (S : Set (Pl K))
  (χ : (Af K)ˣ →* Rˣ) (a : GA K n × GA K 1) (κ : X.KroneckerData R)

def homMat : GA K n := Cx.diag (fun _ => a.2.det) * contra a.1

abbrev homLat : AddSubgroup (Fin n → Af K) := latOf S (homMat a)

def valAt (y : Fin n → Af K) (s : List (AmalgamVertex n K)) (φ : (Fin n → Af K) → R) : R :=
  integ (κ.c (Fin n) (s.map AmalgamVertex.kron)) fun w => if w - y ∈ homLat S a then φ w else 0

def Allowed (s : List (AmalgamVertex n K)) : Prop := ∀ u ∈ s.map AmalgamVertex.kron, ∀ v ∈ s.map AmalgamVertex.kron, u.2 - v.2 ∈ Kron.along v.1.2

variable (X) in
abbrev translationCovering (b : Bool) := (uni X S χ a {endPos n b}).res (Aff.levi.comp (grp X S a).subtype).ker.subtype

variable {S χ a} {a₁ : GA K n} {y y' : Fin n → Af K} {s t : List (AmalgamVertex n K)} {φ : (Fin n → Af K) → R}

theorem homMat_inv : (homMat a)⁻¹.val = radAct false a⁻¹ := by
  have : (a.2.det⁻¹).val = a.2⁻¹.val 0 0 := det_fin_one a.2⁻¹.val
  rw [homMat, _root_.mul_inv_rev, ← map_inv, ← map_inv, Units.val_mul, val_diag, contra_eq, val_inverseTranspose]
  simp only [Pi.inv_apply, this]
  exact (smul_eq_mul_diagonal _ _).symm

theorem stdTest_eq (w : Fin n → Af K) : (stdTest (idem Sᶜ • (a.2⁻¹.val * replicateRow (Fin 1) w * a.1.val)) : R) = if w ∈ homLat S a then 1 else 0 := by
  refine if_congr ?_ rfl rfl
  rw [mem_latOf, homMat_inv]
  simp [-coe_units_inv, radAct, Matrix.mul_apply, mulVec, dotProduct, mul_right_comm _ (w _)]

theorem val_eq_valAt : val S a κ = valAt S a κ 0 := by
  ext s φ
  simp only [val, valAt, stdTest_eq, ite_smul, one_smul, zero_smul, sub_zero]

theorem homLat_le (le : SubLat S a₁ a.1) : homLat S a ≤ homLat S (a₁, a.2) := latOf_le fun i j => by
  rw [show (homMat (a₁, a.2))⁻¹ * homMat a = contra (a.1⁻¹ * a₁)⁻¹ by simp [homMat, mul_assoc]]
  exact le j i

theorem side_sub (lev : IsLev p S) : X.P ⊆ S := X.nonempty.2.1.trans lev.wild

theorem idem_side (lev : IsLev p S) : idem Sᶜ * idem X.Pᶜ = idem Sᶜ := by
  rw [idem_mul, Set.inter_eq_left.2 (Set.compl_subset_compl.2 (side_sub lev))]

variable (X R) in
theorem index_homLat (lev : IsLev p S) (le : SubLat S a₁ a.1) :
    ((homLat S a).relIndex (homLat S (a₁, a.2)) : R) = eps p .univ R (X.cls (part Sᶜ (a₁ / a.1)))⁻¹ := by
  rw [index_latOf R lev (homLat_le le) X.totallyComplex]
  congr 2
  simp only [homMat, map_mul, mul_div_mul_left_eq_div, contra_eq, det_inverseTranspose, inv_div_inv]
  refine idele_ext fun v => ?_
  by_cases h : v ∈ S
  · simp [h]
  · simp [h, mt (side_sub (X := X) lev ·) h]

theorem pt_mem_homLat (lev : IsLev p S) {t} (h : IsInt X S a t) : pt X.P t ∈ homLat S a := by
  have k : part Sᶜ ((levi a)⁻¹ * X.emb (rad false t.2) * levi a) ∈ cong p K _ := h.2
  have e (γ : GeneralLinearOver K (n + 1)) : part Sᶜ (X.emb γ) = part Sᶜ (rat γ) := ga_ext fun v => by
    by_cases h : v ∈ S
    · simp [h]
    · simp [h, mt (side_sub (X := X) lev ·) h]
  rw [map_mul, map_mul, e, ← map_mul, ← map_mul, rat_rad, ← map_inv, levi_mul_rad, map_inv, inv_mul_cancel_right, part_rad] at k
  have : idem Sᶜ • pt X.P t = idem Sᶜ • algebraMap K (Af K) ∘ t.2 := funext fun i => by
    simpa only [← mul_assoc, idem_side lev] using! congr(idem Sᶜ * $(Kron.pt_l X.P t i))
  rw [← idem_mem_latOf, this, idem_mem_latOf, mem_latOf, homMat_inv]
  exact fun j => by simpa using entry_mem_integers_of_mem_cong k (.last n) j.castSucc

theorem isSch_at (m : φ ∈ schwartzOnComponents n R S) : IsSch .univ fun w => if w - y ∈ homLat S a then φ w else 0 := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨U, u, rfl⟩ := m
    obtain ⟨C, c, k⟩ := bounded_latOf S (homMat a)
    have l : IsClopen (homLat S a : Set (Fin n → Af K)) := ⟨(homLat S a).isClosed_of_isOpen isOpen_latOf, isOpen_latOf⟩
    have o := (l.preimage (continuous_sub_right y)).inter (u.isClopen.preimage (continuous_const_smul (idem S)))
    simpa [ite_and] using IsSch.ite (O := .univ) ⟨(u.1.add (c.add (isCompact_singleton (x := idem Sᶜ • y)))).of_isClosed_subset o.1 fun w h =>
      ⟨_, h.2, _, Set.add_mem_add (k _ h.1) rfl, by simp [smul_sub, ← add_smul]⟩, o.2, Set.subset_univ _⟩ (1 : R)
  | zero => simpa using IsSch.zero
  | add _ _ _ _ a b => simpa only [Pi.add_apply, ite_add_zero] using a.add b
  | smul r _ _ a => simpa using a.const_smul r

theorem eventually_translate_eq_of_mem_sch (m : φ ∈ schwartzOnComponents n R S) : ∀ᶠ u in 𝓝 (idem Sᶜ • y), ∀ w, φ (w - u) = φ w := by
  induction m using Submodule.span_induction with
  | mem _ m =>
    obtain ⟨U, u, rfl⟩ := m
    obtain ⟨V, v, k⟩ := compact_open_separated_add_right u.1 u.2 le_rfl
    have c := (continuous_const_smul (idem S)).tendsto' (idem Sᶜ • y) 0 (by simp [smul_smul])
    filter_upwards [c.eventually_mem v, c.neg.eventually_mem (by simpa using v)] with x a b w
    exact if_congr ⟨fun h => k ⟨_, h, _, a, by simp [smul_sub]⟩, fun h => k ⟨_, h, _, b, by simp [sub_eq_add_neg]⟩⟩ rfl rfl
  | zero => simp
  | add _ _ _ _ a b => exact (a.and b).mono fun u h w => by simp [h.1, h.2]
  | smul r _ _ a => exact a.mono fun u h w => by simp [h]

theorem near_homLat : ∀ᶠ u in 𝓝 (idem Sᶜ • y), u - y ∈ homLat S a := by
  have k : idem Sᶜ • y - y ∈ homLat S a := by rw [← idem_mem_latOf]; simp [smul_sub, smul_smul]
  simpa only [SetLike.mem_coe] using ((continuous_sub_right y).tendsto (idem Sᶜ • y)).eventually_mem ((isOpen_latOf (S := S) (A := homMat a)).mem_nhds k)

theorem valAt_congr (h : y' - y ∈ homLat S a) : valAt S a κ y = valAt S a κ y' := by
  ext s φ
  exact congrArg _ (funext fun w => if_congr (by rw [← sub_add_sub_cancel w y' y, add_mem_cancel_right h]) rfl rfl)

theorem valAt_nil : valAt S a κ y [] φ = 0 := by simp [valAt, (κ.cocycle _).nil, integ]

theorem subLat_self : SubLat S a₁ a₁ := fun i j v => by
  by_cases h : i = j <;> by_cases k : v ∈ S <;> simp [h, k, ArtinSoluble.Z.K.Ad.val_eq, ArtinSoluble.Z.K.Ad.ev_idem]

theorem valAt_zero (lev : IsLev p S) : valAt S a κ y s 0 = 0 := by
  simpa [val, valAt] using ((val_cocycle a .univ κ lev subLat_self).1.lin s).zero

namespace Allowed
variable (h : Allowed s) (m : φ ∈ schwartzOnComponents n R S)
include h

theorem lin : LinOn (schwartzOnComponents n R S) (valAt S a κ y s) :=
  have d := (κ.cocycle _).dist _ h
  ⟨fun _ a _ b => by simp only [valAt, Pi.add_apply, ite_add_zero]; exact integ_add d (isSch_at a) (isSch_at b),
    fun r _ m => by simpa [valAt] using integ_smul d (isSch_at (a := a) (y := y) m) r⟩

include m

theorem null {x} (mx : x ∈ s) (z : ∀ w, w - pt X.P x.t ∈ Kron.stable X.P ((s.map AmalgamVertex.kron).map (·.1.2)) → w - y ∈ homLat S a → φ w = 0) :
    valAt S a κ y s φ = 0 := by
  refine integ_eq_zero (isSch_at (a := a) (y := y) m) fun U u k => (κ.cocycle (Fin n)).supp (s.map AmalgamVertex.kron) U h u (Set.disjoint_left.2 fun w i b => ?_)
  have := b x.kron (List.mem_map_of_mem mx)
  exact Function.mem_support.1 (k i) (ite_eq_right_iff.2 (z w this))

theorem closed : cob (valAt S a κ y · φ) s = 0 := by
  refine .trans ?_ (integ_eq_zero (isSch_at (a := a) (y := y) m) fun U u _ => (κ.cocycle _).closed _ U h u)
  rw [integ_cob (fun t k => (κ.cocycle _).dist t fun u a v b => h u (k a) v (k b)) (isSch_at m), cob_map]
  rfl

theorem shift (τ) : valAt S a κ (pt X.P τ + y) (s.map (.move ⟨τ, 1⟩)) (fun w => φ (w - pt X.P τ)) = valAt S a κ y s φ := by
  rw [valAt, ← integ_image (add_left_surjective (pt X.P τ))]
  simp only [add_sub_add_left_eq_sub, add_sub_cancel_left]
  refine integ_congr (isSch_at m) fun U u _ => ?_
  rw [← (κ.cocycle _).sym _ (.inr ⟨τ, rfl⟩) _ U h u]
  simp [Function.comp_def, AmalgamVertex.kron, AmalgamVertex.move]

theorem val_sum (le : SubLat S a₁ a.1) [Fintype (homLat S (a₁, a.2) ⧸ (homLat S a).addSubgroupOf (homLat S (a₁, a.2)))] :
    val S (a₁, a.2) κ s φ = ∑ y : homLat S (a₁, a.2) ⧸ (homLat S a).addSubgroupOf (homLat S (a₁, a.2)), valAt S a κ y.out s φ := by
  rw [val_eq_valAt]
  unfold valAt
  rw [← integ_sum ((κ.cocycle _).dist _ h)]
  swap; exact fun _ _ => isSch_at m
  refine congrArg _ (funext fun w => ?_)
  rw [sub_zero]
  split_ifs with k
  · have (y : homLat S (a₁, a.2) ⧸ (homLat S a).addSubgroupOf (homLat S (a₁, a.2))) : w - y.out ∈ homLat S a ↔ QuotientAddGroup.mk ⟨w, k⟩ = y := by
      conv_rhs => rw [← QuotientAddGroup.out_eq' y, QuotientAddGroup.eq_iff_sub_mem]
      rfl
    simp [this]
  · exact (Finset.sum_eq_zero fun y _ => if_neg fun e => k (by simpa using add_mem (homLat_le le e) y.out.2)).symm

end Allowed

theorem last_ne (pos : n ≠ 0) : Fin.last n ≠ 0 := by simpa

theorem k_ne_zero_of_ok_endPos_true (pos : n ≠ 0) (o : AmalgamFibre.Ok X S a {endPos n true} s) {x} (mx : x ∈ s) : x.k ≠ 0 := (o x mx).1.trans_ne (last_ne pos)

theorem allowed_true (pos : n ≠ 0) (o : AmalgamFibre.Ok X S a {endPos n true} s) : Allowed s := by
  simp only [Allowed, List.forall_mem_map]
  intro u a v b
  simp [AmalgamVertex.kron, Kron.along, k_ne_zero_of_ok_endPos_true pos o b, ((o u a).2.2 v b).2.2.resolve_right fun e => k_ne_zero_of_ok_endPos_true pos o a (e u a)]

theorem valAt_true (lev : IsLev p S) (pos : n ≠ 0) (o : AmalgamFibre.Ok X S a {endPos n true} s) (m : φ ∈ schwartzOnComponents n R S) (ne : y ∉ homLat S a) :
    valAt S a κ y s φ = 0 := by
  obtain rfl | e := eq_or_ne s []
  · exact valAt_nil κ
  obtain ⟨x, mx⟩ := s.exists_mem_of_ne_nil e
  refine (allowed_true pos o).null κ m mx fun w st k => (ne ?_).elim
  have : idem X.Pᶜ • (w - pt X.P x.t) = 0 := funext fun i => by
    simpa using st.2 (Pi.single i 1) (by simp only [List.forall_mem_map]; intro x m; simp [AmalgamVertex.kron, k_ne_zero_of_ok_endPos_true pos o m])
  have l : w - pt X.P x.t ∈ homLat S a := by rw [← idem_mem_latOf, ← idem_side (X := X) lev, mul_smul, this, smul_zero]; exact zero_mem _
  simpa using sub_mem (add_mem l (pt_mem_homLat lev (o x mx).2.1)) k

def Flat (c : Fin n → K) (s : List (AmalgamVertex n K)) : Prop := ∀ x ∈ s, x.k = 0 ∧ x.t.1 = c

theorem exists_flat (pos : n ≠ 0) (o : AmalgamFibre.Ok X S a {endPos n false} s) : ∃ c, Flat c s := by
  obtain _ | ⟨y, s⟩ := s
  · simp [Flat]
  exact ⟨y.t.1, fun x m => ⟨(o x m).1, ((o x m).2.2 y (by simp)).2.1.resolve_right fun e => last_ne pos ((e x m).symm.trans (o x m).1)⟩⟩

theorem Flat.allowed {c} (f : Flat c s) : Allowed s := by
  simp only [Allowed, List.forall_mem_map]
  intro u a v b
  simp [AmalgamVertex.kron, Kron.along, f u a, f v b]

theorem Flat.prism {c x} (f : Flat c s) (le : t ⊆ s ++ s.map (.move ⟨(0, x), 1⟩)) : Flat c t := fun v m => by
  obtain k | k := List.mem_append.1 (le m)
  · exact f v k
  obtain ⟨u, l, rfl⟩ := List.mem_map.1 k
  simpa using f u l

theorem sub_cases {T} (m : φ ∈ if AmalgamFibre.Ok X S a T s then schwartzOnComponents n R S else ⊥) : φ = 0 ∨ AmalgamFibre.Ok X S a T s ∧ φ ∈ schwartzOnComponents n R S := by
  split_ifs at m with o
  exacts [.inr ⟨o, m⟩, .inl m]

variable (lev : IsLev p S)
include lev

theorem tcov_valid {b} : (translationCovering X S χ a b).Valid := (valid_uni χ a _ lev).res _ Subtype.val_injective

variable (pos : n ≠ 0)
include pos

theorem valAt_comb {γ r ψ θ} (x) (c : (translationCovering X S χ a false).Comb s γ r φ ψ θ) (le : t ⊆ s ++ s.map (.move ⟨(0, x), 1⟩)) :
    valAt S a κ y (t.map (.move γ.1.1)) θ = r • valAt S a κ y t φ + valAt S a κ y t ψ := by
  obtain ⟨m₁, m₂, z, m₃, nu, rfl⟩ := c
  by_cases o : AmalgamFibre.Ok X S a {endPos n false} s <;> simp only [Sys.res_sub, uni_sub, o, if_true, if_false, Submodule.mem_bot] at m₁ m₂ m₃
  swap
  · simp only [m₁, m₂, m₃, smul_zero, add_zero, ((tcov_valid lev).lin γ).map_zero, valAt_zero κ lev]
  obtain rfl | e := eq_or_ne t []
  · simp [valAt_nil]
  obtain ⟨v, mv⟩ := t.exists_mem_of_ne_nil e
  obtain ⟨c, f⟩ := exists_flat pos o
  have g := f.prism le
  have m₄ := add_mem (Submodule.smul_mem _ r m₁) m₂
  have z0 : valAt S a κ y t z = 0 := g.allowed.null κ m₃ mv fun w st _ => nu w fun b e => by
    obtain ⟨u, mu⟩ := s.exists_mem_of_ne_nil (by rintro rfl; simpa using le mv)
    cases b
    · refine ⟨u, mu, funext fun i => ?_⟩
      simpa [mul_sub, Kron.pt_x, f u mu, g v mv] using st.1 (Pi.single i 1) (by simp only [List.forall_mem_map]; intro x m; simp [AmalgamVertex.kron, g x m])
    · exact (last_ne pos ((e u mu).symm.trans (f u mu).1)).elim
  obtain ⟨⟨⟨τ, μ⟩, k⟩, q⟩ := γ
  obtain rfl : μ = 1 := q
  have := g.allowed.shift (a := a) (y := y) κ (add_mem m₄ m₃) τ
  rw [← valAt_congr κ (y := y) (by simpa using pt_mem_homLat lev ((mem_grp a lev _).1 k).1), (g.allowed.lin κ).add _ m₄ _ m₃, z0, add_zero,
    (g.allowed.lin κ).comb r m₁ m₂] at this
  refine .trans (congrArg _ (funext fun w => ?_)) this
  simp [wt, Aff.mv, Kron.pt_neg, neg_add_eq_sub]

theorem isCo_false (y) : (translationCovering X S χ a false).IsCo (valAt S a κ y) :=
  .of_comb (tcov_valid lev) (fun _ => valAt_nil κ) fun _ _ _ _ _ _ _ c => valAt_comb κ lev pos 0 c (by simp)

theorem valAt_false (y) {z : (translationCovering X S χ a false).Ch} (cl : d z = 0) : Sys.desc _ (valAt S a κ y) z = Sys.desc _ (val S a κ) z := by
  have co (x) : (translationCovering X S χ a false).IsCo fun s φ => prism id (AmalgamVertex.move ⟨(0, x), 1⟩) (valAt S a κ y · φ) s :=
    .of_comb (tcov_valid lev) (fun _ => rfl) fun s _ γ r _ _ _ c => CapAux.prism_comb id (AmalgamVertex.move ⟨(0, x), 1⟩) (AmalgamVertex.move γ.1.1) (AmalgamVertex.move γ.1.1) (fun _ => rfl)
      (fun i => by simp [AmalgamVertex.move, show γ.1.1.m = 1 from γ.2, add_left_comm]) r _ s
      (fun i m => ⟨List.mem_append_left _ m, List.mem_append_right _ (List.mem_map_of_mem m)⟩) fun t => valAt_comb κ lev pos x c
  have key (z : (translationCovering X S χ a false).Ch) : ∀ᶠ u in 𝓝 (idem Sᶜ • y), ∀ x, pt X.P (0, x) = u →
      Sys.desc _ (fun s φ => prism id (AmalgamVertex.move ⟨(0, x), 1⟩) (valAt S a κ y · φ) s) (d z) + Sys.desc _ (valAt S a κ y) z = Sys.desc _ (valAt S a κ 0) z := by
    induction z using Sys.Ch.ind with
    | add _ _ a b => exact (a.and b).mono fun u h x e => by simp only [map_add, ← h.1 x e, ← h.2 x e]; abel
    | of s φ m =>
      obtain rfl | ⟨o, k⟩ := sub_cases m
      · simp
      obtain ⟨c, f⟩ := exists_flat pos o
      filter_upwards [eventually_translate_eq_of_mem_sch (y := y) k, near_homLat (a := a) (S := S) (y := y)]
      rintro _ un me x rfl
      have z : prism id (AmalgamVertex.move ⟨(0, x), 1⟩) (cob (valAt S a κ y · φ)) s = 0 := prism_mem (S := (⊥ : AddSubgroup R)) fun t u _ =>
        (f.prism (x := x) fun i m => by
          obtain ⟨j, l, rfl | rfl⟩ := u i m
          exacts [List.mem_append_left _ l, List.mem_append_right _ (List.mem_map_of_mem l)]).allowed.closed κ k
      rw [(co x).desc_d (tcov_valid lev) m, (isCo_false κ lev pos _).desc_of m, (isCo_false κ lev pos _).desc_of m, cob_prism, z,
        ← f.allowed.shift (y := 0) κ k (0, x), add_zero, ← valAt_congr κ me]
      simp [un]
  obtain ⟨x, k⟩ := ArtinSoluble.Z.K.Ad.dense_diag.mem_nhds (((continuous_const_smul (idem X.Pᶜ)).tendsto' (idem Sᶜ • y) _
    (by rw [smul_smul, mul_comm, idem_side lev])).eventually (key z))
  simpa [cl, val_eq_valAt] using k x (funext fun i => by simp [Kron.pt])

theorem val_end (le : SubLat S a₁ a.1) (b) {z : (translationCovering (R := R) X S 1 a b).Ch} (cl : d z = 0) : Sys.desc _ (val S (a₁, a.2) κ) z =
    (if b then 1 else (eps p .univ R (X.cls (part Sᶜ (a₁ / a.1)))⁻¹ : R)) * Sys.desc _ (val S a κ) z := by
  have := @Fintype.ofFinite _ (finite_latOf lev (homLat_le le))
  have co {a₁} (le : SubLat S a₁ a.1) : (translationCovering (R := R) X S 1 a b).IsCo (val S (a₁, a.2) κ) :=
    have k := (val_cocycle a {endPos n b} κ lev le).1; ⟨k.1, k.2, k.3, fun g => k.4 ⟨g, congrArg Prod.fst g.2⟩⟩
  cases b
  · have : (translationCovering (R := R) X S 1 a false).desc (val S (a₁, a.2) κ) =
        ∑ y : homLat S (a₁, a.2) ⧸ (homLat S a).addSubgroupOf (homLat S (a₁, a.2)), Sys.desc _ (valAt S a κ y.out) := Sys.hom_ext fun s _ φ m => by
      obtain rfl | ⟨o, k⟩ := sub_cases m
      · simp
      simp only [(co le).desc_of m, LinearMap.sum_apply, (isCo_false κ lev pos _).desc_of m]
      exact (exists_flat pos o).choose_spec.allowed.val_sum κ k le
    rw [this, ← index_homLat R X lev le]
    simp only [LinearMap.sum_apply, valAt_false κ lev pos _ cl, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, nsmul_eq_mul]
    rfl
  rw [if_pos rfl, one_mul]
  refine LinearMap.congr_fun (Sys.hom_ext fun s _ φ m => ?_) z
  obtain rfl | ⟨o, k⟩ := sub_cases m
  · simp
  have e (y : homLat S (a₁, a.2) ⧸ (homLat S a).addSubgroupOf (homLat S (a₁, a.2))) : y.out.1 ∈ homLat S a ↔ y = 0 := by
    conv_rhs => rw [← QuotientAddGroup.out_eq' y, QuotientAddGroup.eq_zero_iff]
    rfl
  rw [(co le).desc_of m, (co subLat_self).desc_of m, (allowed_true pos o).val_sum κ k le,
    Fintype.sum_eq_single 0 fun y ne => valAt_true κ lev pos o k (mt (e y).1 ne), ← valAt_congr κ (y := 0) (by simp [e]), val_eq_valAt]

end ArtinAllFields.Zeta.Edge
