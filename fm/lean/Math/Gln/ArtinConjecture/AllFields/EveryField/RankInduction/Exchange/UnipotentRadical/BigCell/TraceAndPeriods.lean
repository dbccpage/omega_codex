import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.ParabolicGroup
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.UnipotentRadical.BigCell.SchwartzFunctions
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.UniversalTrace
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.SchwartzFunctions
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
open Topology Filter Function Sh _root_.ArtinAllFields.Cx Lc
open scoped Face Pointwise
open CategoryTheory
open Kron (IsTest IsDist kuhn)
open ArtinSoluble.Z.K (cob cob_map)
open StandardResolution₂ (LC)
variable {p M g k : ℕ} [Fact p.Prime] {K R H W : Type} [Field K] [NumberField K] [CommRing R] [Group H] [AddCommGroup W] [Module R W] {V : Set (Pl K)}
  {𝔅 𝔅' : Set (GA K (M + M) × H × R)} {π : Rep.{0} R H} {Q : Subgroup (GA K (M + M))} {A : Representation R Q π} {Z : Rep.{0} R (GA K (M + M))}

def flip (q : Half M V) : GA K (M + M) := (un (org q) * yy M V)⁻¹ * (q * yy M V)

theorem flip_off {v} (h : v ∉ V) (q : Half M V) : evG v (flip q) = evG v q.1 := by simp [flip, evG_un_of_notMem h, evG_yy_of_not_mem h]
theorem flip_on {v} (h : v ∈ V) (q : Half M V) : evG v (flip q) = evG v (Face.levi (lev q).swap) :=
  Face.toBlockMatrix_injective (by simp [flip, evG_half h q, mul_assoc, bl_evG_yy_eq_fromBlocks h, Matrix.fromBlocks_multiply])
theorem flip_mem (q : Half M V) : flip q ∈ Half M V := mem_half.2 fun v h => by simp [flip_on h]

def mv (q : Half M V) : Nil M V ≃ₜ Nil M V := (Homeomorph.smul (adj q)).trans (.addLeft (org q))
theorem mv_apply (q : Half M V) (n) : mv q n = org q + adj q • n := rfl

theorem cell_mv (q : Half M V) (n) : q.1⁻¹ * (un (mv q n) * yy M V) = un n * yy M V * (flip q)⁻¹ := by
  rw [mv_apply, add_comm (org q), AddChar.map_add_eq_mul, eq_mul_inv_of_mul_eq (un_adj_smul_mul q n), flip]; group

variable (V 𝔅 π) in
def opn : Submodule R (indSub 𝔅 π) := ⟨⟨⟨{f | ∀ a, ¬ IsBig V a → f.1 a = 0}, fun x y a n => by simp [x a n, y a n]⟩, fun _ _ => rfl⟩, fun r f x a n => by simp [x a n]⟩

theorem indRho_mem_opn {q} (h : q ∈ Half M V) {f} (m : f ∈ opn V 𝔅 π) : indRho 𝔅 π q f ∈ opn V 𝔅 π := fun _ n => m _ (mt (big_left (inv_mem h)).1 n)

def IsCut (u : Nil M V → GA K (M + M)) : Prop := Continuous u ∧ Tendsto u (cocompact _) (𝓝 1) ∧ ∀ n, ¬ IsBig V (u n * (un n * yy M V))

def cut (u : Nil M V → GA K (M + M)) (n : Nil M V) : Module.End R (indSub 𝔅 π) := indRho 𝔅 π (un n * yy M V)⁻¹ ∘ₗ (1 - indRho 𝔅 π (u n)⁻¹)

theorem cut_apply (u) (n : Nil M V) (f : indSub 𝔅 π) (a) : (cut u n f).1 a = f.1 (un n * yy M V * a) - f.1 (u n * (un n * yy M V) * a) := by simp [cut, mul_assoc]

variable {u : Nil M V → GA K (M + M)}
theorem IsCut.eq (h : IsCut u) {f} (m : f ∈ opn V 𝔅 π) (n) {q} (k : q ∈ Half M V) : (cut u n f).1 q = f.1 (un n * yy M V * q) := by
  rw [cut_apply, m _ (mt (big_right k).1 (h.2.2 n)), sub_zero]

theorem isSch_indRho {F : Nil M V → indSub 𝔅 π} (h : IsSch .univ F) (c : Continuous u) : IsSch .univ fun n => indRho 𝔅 π (u n) (F n) :=
  h.of_le (lc_act (isSm_ind₂ 𝔅 π) c h.smooth) fun _ e => by rw [e, map_zero]

theorem IsCut.isSchwartz_cut (h : IsCut u) (f : indSub 𝔅 π) : IsSch .univ (cut u · f) := by
  obtain ⟨C, c, e⟩ := mem_cocompact.1 (h.2.1.eventually f.2.2.1)
  exact isSch_indRho (F := fun n => f - indRho 𝔅 π (u n)⁻¹ f) ⟨(lc_act (isSm_ind₂ 𝔅 π) h.1.inv (.const f)).comp (f - ·),
    .intro c fun n m => Subtype.ext (funext fun a => by simp [e m a]), Set.subset_univ _⟩ continuous_cell.fun_inv

variable (𝔅' A) in
def IsRep : Prop := (∀ w, IsLocallyConstant (A · w)) ∧ (∀ b ∈ 𝔅', ∃ m, ∀ w, b.2.2 • π.ρ b.2.1 w = A ⟨b.1, m⟩ w) ∧ ∀ b ∈ Q, ∃ x, (b, x) ∈ 𝔅'

theorem IsRep.eq (h : IsRep 𝔅' A) {q : Q} {x} (m : (q.1, x) ∈ 𝔅') (w) : A q w = x.2 • π.ρ x.1 w := ((h.2.1 _ m).2 w).symm

theorem IsRep.extend (h : IsRep 𝔅' A) (cp : Cpt 𝔅') (sm : IsSmoothRep Z) {r : C(GA K (M + M), Q)} (hr : ∀ (q : Q) a, r (q * a) = q * r a) (ψ : List (GA K (M + M)) → Z →ₗ[R] π)
    (nil : ∀ f, ψ [] f = 0) (len : ∀ f s, s.length ≠ k → ψ s f = 0) (lc : ∀ f, LC (ψ · f)) :
    ∃ Φ : Z ⟶ (std k).obj ((ind 𝔅').obj π), (∀ f s, atOne Φ f s = A (r (s.headD 1)) (ψ (s.map ((r (s.headD 1))⁻¹.1 * ·)) (Z.ρ (r (s.headD 1))⁻¹.1 f))) ∧
      ∀ f, (∀ (q : Q) s, ψ (List.map (q.1 * ·) s) (Z.ρ q f) = A q (ψ s f)) → atOne Φ f = (ψ · f) := by
  suffices IsCoch 𝔅' k (V := Z) (π := π) (.pi fun s => A (r (s.headD 1)) ∘ₗ ψ (s.map ((r (s.headD 1))⁻¹.1 * ·)) ∘ₗ Z.ρ (r (s.headD 1))⁻¹.1) from
    (cp.frob sm this).imp fun Φ e => by
      rw [e]; exact ⟨fun _ _ => rfl, fun f x => funext fun s => (congrArg (A _) (x _ s)).trans (A.self_inv_apply ..)⟩
  refine ⟨fun f s l => by simp [len, l], fun f Y _ l => ?_, fun b m f s => ?_⟩
  · have c : Continuous fun y => r ((l.map (· y)).headD 1) := by cases l <;> simp <;> fun_prop
    have i := continuous_subtype_val.comp c.inv
    simpa [comp_def] using Par.lc_apply (fun w => (h.1 w).comp_continuous c)
      (Par.lc_apply (fun f => lc f Y (l.map fun x => ⟨_, i.mul x.continuous⟩)) (lc_act sm i (.const f)))
  · obtain ⟨m, e⟩ := h.2.1 b m
    cases s <;> simp [nil, e, hr ⟨_, m⟩, mul_assoc, comp_def]

variable (g) in
structure IsMeas (χ : Half M V → R) (μ : List (GA K (M + M)) → Set (Nil M V) → R) : Prop where
  deg : ∀ s, s.length ≠ g + 1 → μ s = 0
  dist : ∀ s, IsDist .univ (μ s)
  closed : ∀ s U, IsTest .univ U → cob (μ · U) s = 0
  lc : ∀ U, IsTest .univ U → LC (μ · U)
  eqv : ∀ q s U, IsTest .univ U → χ q * μ (List.map (q.1 * ·) s) (mv q '' U) = μ s U

theorem exists_meas [Algebra ℤ_[p] R] (X : Side p K) (nil : IsNilpotent (p : R)) (hg : M * M * ∑ᶠ v ∈ V, locDeg p v = g) :
    ∃ (e : Nil M V →+ Fin g → ℚ_[p]) (L : AddSubgroup (Nil M V)) (t : _) (μ : _ → Set (Nil M V) → R), IsAdic p e ∧ Tori.Std e L (.id _) t ∧ IsMeas g (fun q => (eps p V R (adj q).det⁻¹).val) μ ∧
      ∃ m : R, m * kuhn (μ · L) (fun I => un (∑ i ∈ I, t i)) = 1 := by
  subst hg
  obtain ⟨e, ad, -, ori⟩ := exists_adic_nil M V X
  obtain ⟨L, t, st⟩ := Tori.exists_std ad (π := .id _) denseRange_id
  obtain ⟨tr, h, per, -⟩ := Bd.Loc.exists_isTr ad nil ((Units.coeHom _).comp ((eps p V ℤ_[p]).comp Matrix.GeneralLinearGroup.det⁻¹)) ori (.id _) continuous_id
    (fun _ => rfl) (fun _ _ => rfl) fun x (z : x = 0) => by rw [z, map_zero]
  obtain ⟨r, c, hr, one⟩ : ∃ r : _ → Half M V, Continuous r ∧ (∀ (q : Half M V) a, r (q.1 * a) = q * r a) ∧ r 1 = 1 :=
    let ⟨r, h⟩ := exists_retr (Half M V) isClosed_up; ⟨(r · * (r 1)⁻¹), r.continuous.mul_const _, fun q a => by simp only [h, mul_assoc], mul_inv_cancel _⟩
  obtain ⟨m, hm⟩ := h.dvd ad nil per st
  refine ⟨e, L, t, fun s => tr (s.map fun a => (org (r a), adj (r a))), ad, st, ⟨fun s l => h.deg _ (by rwa [List.length_map]), fun _ => h.dist _,
    fun s U t => (cob_map _ (tr · U) s).symm.trans (h.closed _ U t), fun U t Y _ l => ?_, fun q s U t => ?_⟩, m, ?_⟩
  · simpa only [List.map_map, comp_def] using h.smooth l _ (fun x => continuous_frame.comp (c.comp x.continuous)) t
  · rw [← h.eqv (org q) (adj q) _ U t]; simp only [List.map_map, comp_def, hr, origin_mul₂, map_mul]; rfl
  · have k (n : Nil M V) : r (un n) = ⟨_, un_mem_half n⟩ := by simpa [one] using hr ⟨_, un_mem_half n⟩ 1
    simpa only [Kron.kuhn_map _ _ (tr · L), k, org_un_and_adj_un] using hm

theorem IsMeas.exists_trace {χ μ} (h : IsMeas g χ μ) (cu : IsCut u) (cp : Cpt 𝔅') (cl : IsClosed (Q : Set (GA K (M + M)))) (le : Q ≤ Half M V) {P : Rep.{0} R H → Prop}
    (rep : ∀ π, P π → ∃ A : Representation R Q π, IsRep 𝔅' A) (sw : ∀ (q : Half M V) x, (q.1, x) ∈ 𝔅' → (flip q, x.1, χ q * x.2) ∈ 𝔅) :
    ∃ t : ∀ π, (ind 𝔅).obj π ⟶ (std (g + 1)).obj ((ind 𝔅').obj π), (∀ π π' (f : π ⟶ π'), P π → P π' → (ind 𝔅).map f ≫ t π' = t π ≫ (std _).map ((ind 𝔅').map f)) ∧
      ∀ π, P π → ∀ f ∈ opn V 𝔅 π, ∀ s, cob (atOne (t π) f) s = 0 ∧ atOne (t π) f s = integ (μ s) fun n => f.1 (un n * yy M V * 1) := by
  obtain ⟨r, hr⟩ := exists_retr Q cl
  choose A rep using rep
  have sc {π} (f : indSub 𝔅 π) : IsSch .univ fun n => (cut u n f).1 1 := (cu.isSchwartz_cut f).comp (·.1 1) rfl
  obtain ⟨ψ, hψ⟩ : ∃ ψ : ∀ π : Rep.{0} R H, _ → indSub 𝔅 π →ₗ[R] π, ∀ π s f, ψ π s f = integ (μ s) fun n => (cut u n f).1 1 :=
    ⟨fun π s => ⟨⟨fun f => integ (μ s) fun n => (cut u n f).1 1, fun f f' => by simpa using integ_add (h.dist s) (sc f) (sc f')⟩,
      fun r f => by simpa using integ_smul (h.dist s) (sc f) r⟩, fun _ _ _ => rfl⟩
  have len (π f s) (l : List.length s ≠ g + 1) : ψ π s f = 0 := (hψ ..).trans (integ_eq_zero (sc f) fun U _ _ => congrFun (h.deg s l) U)
  have ex (π m) := (rep π m).extend cp (isSm_ind₂ 𝔅 π) hr (ψ π) (fun _ => len _ _ _ (by simp)) (len π) fun f Y _ l => by
    simp only [hψ, (sc f).integ_eq (h.dist _).empty, ← Finset.sum_fn]
    refine (StandardResolution₂.lcs π Y).sum_mem fun w _ => ?_
    obtain rfl | n := eq_or_ne w 0
    · simp only [smul_zero]; exact zero_mem _
    · exact (h.lc _ ((sc f).fibre n) Y l).comp (· • w)
  have ne (π) : Nonempty ((ind 𝔅).obj π ⟶ (std (g + 1)).obj ((ind 𝔅').obj π)) := ⟨0⟩
  choose! t e op using ex
  refine ⟨t, fun π π' φ m m' => atOne_ext fun f s => ?_, fun π m f o s => ?_⟩
  · change atOne (t π') (indMap 𝔅 φ f) s = φ.hom (atOne (t π) f s)
    obtain ⟨x, k⟩ := (rep π m).2.2 _ (r (s.headD 1)).2
    rw [e π m, e π' m', (rep π m).eq k, (rep π' m').eq k, map_smul, Rep.hom_comm_apply, hψ, hψ]
    refine congrArg (x.2 • π'.ρ _ ·) (.trans ?_ (integ_map (h.dist _) (sc _) φ.hom.toLinearMap))
    simp only [cut_apply, map_sub]; rfl
  rw [op π m f fun q s => ?_]
  · simp only [hψ]
    exact ⟨(integ_cob (fun _ _ => h.dist _) (sc f)).symm.trans (integ_eq_zero (sc f) fun U t _ => h.closed s U t), by simp only [cu.eq o _ (one_mem _)]⟩
  obtain ⟨x, k⟩ := (rep π m).2.2 _ q.2
  rw [hψ, hψ, ← integ_map (h.dist s) (sc f)]
  refine Bd.Loc.integ_move (mv ⟨_, le q.2⟩).surjective (Bd.Loc.dist_image (mv _).isHomeomorph (h.dist _)) _ (h.eqv ⟨_, le q.2⟩ s) ((sc f).comp _ (map_zero _)) fun n => ?_
  refine (cu.eq (indRho_mem_opn (le q.2) o) _ (one_mem _)).trans ?_
  rw [cu.eq o _ (one_mem _), mul_one, mul_one, indRho_apply, cell_mv ⟨_, le q.2⟩, ← f.2.1 _ (sw ⟨_, le q.2⟩ x k), inv_mul_cancel_right, (rep π m).eq k, mul_smul]

def IsBox (b : Set (Nil M V) → indSub 𝔅 π →ₗ[R] opn V 𝔅 π) : Prop :=
  ∀ U, IsTest .univ U → ∀ w n, ∀ q ∈ Half M V, (b U w).1.1 (un n * yy M V * q) = if n ∈ U then w.1 q else 0

def period (Φ : Z ⟶ (std k).obj ((ind 𝔅').obj π)) (t : Fin g → Nil M V) : Z →ₗ[R] indSub 𝔅' π :=
  kuhn (fun s => .proj s ∘ₗ (stdSub ((ind 𝔅').obj π) k).subtype ∘ₗ Φ.hom.toLinearMap) fun I => un (∑ i ∈ I, t i)

theorem period_apply (Φ : Z ⟶ (std k).obj ((ind 𝔅').obj π)) (t : Fin g → Nil M V) (f a) :
    (period Φ t f).1 a = kuhn (atOne Φ (Z.ρ a⁻¹ f)) fun I => a⁻¹ * un (∑ i ∈ I, t i) := by
  simp only [← Kron.kuhn_map _ (a⁻¹ * ·), ← eq_atOne]
  exact Kron.map_kuhn _ _ (AddMonoidHom.mk' (fun F : Z →ₗ[R] indSub 𝔅' π => (F f).1 a) fun _ _ => rfl)

variable (fin : V.Finite)
include fin

theorem flip_eq {q : Half M V} (h : yy M V * (q * yy M V) ∈ Half M V) : flip q = yy M V * (q * yy M V) := by
  obtain ⟨z, k⟩ := exists_coord M fin
  have k := (k (q * yy M V) (by simpa using big_cell 0 h)).2
  simp [flip, ((k _).1 (flip_mem q)).symm.trans ((k 0).1 (by simpa))]

theorem opn_ext_of_eq_on_big_cell {f f'} (m : f ∈ opn V 𝔅 π) (m' : f' ∈ opn V 𝔅 π) (h : ∀ n : Nil M V, ∀ q ∈ Half M V, f.1 (un n * yy M V * q) = f'.1 (un n * yy M V * q)) : f = f' := by
  ext a
  by_cases b : IsBig V a
  · obtain ⟨n, q, k, rfl⟩ := b.exists_cell fin; exact h n q k
  · rw [m a b, m' a b]

section
variable (cp : Cpt 𝔅) (sub : ∀ b ∈ 𝔅, b.1 ∈ Half M V)
include cp sub
theorem exists_opn_of_isSch {F : Nil M V → indSub 𝔅 π} (h : IsSch .univ F) : ∃ f : opn V 𝔅 π, ∀ n, ∀ q ∈ Half M V, f.1.1 (un n * yy M V * q) = (F n).1 q := by
  obtain ⟨F', o, e, z⟩ := exists_ext fin (isSch_indRho h continuous_cell)
  exact ⟨⟨⟨_, cp.diag (fun b m a => o.inv a _ (sub b m)) o.lc⟩, fun a n => congrArg (·.1 a) (z a n)⟩, fun n q m => by simp only [o.inv _ q m, e, indRho_apply, inv_mul_cancel_left]⟩

theorem exists_linear (F : Nil M V → W →ₗ[R] indSub 𝔅 π) (h : ∀ w, IsSch .univ (F · w)) :
    ∃ E : W →ₗ[R] opn V 𝔅 π, ∀ w n, ∀ q ∈ Half M V, (E w).1.1 (un n * yy M V * q) = (F n w).1 q := by
  choose E e using fun w => exists_opn_of_isSch fin cp sub (h w)
  refine ⟨⟨⟨E, fun _ _ => ?_⟩, fun _ _ => ?_⟩, e⟩ <;> exact Subtype.ext (opn_ext_of_eq_on_big_cell fin (Subtype.prop _) (Subtype.prop _) fun n q m => by simp [e _ n q m])

variable (π) in
theorem exists_box : ∃ b : _ → _ →ₗ[R] opn V 𝔅 π, IsBox b := by
  choose! b e using fun U (t : IsTest .univ U) => exists_linear (π := π) fin cp sub (fun n => if n ∈ U then .id else 0) fun w => by
    simpa [DFunLike.ite_apply] using IsSch.ite t w
  exact ⟨b, fun U t w n q m => by rw [e U t w n q m]; split_ifs <;> rfl⟩
end

variable {b : _ → _ →ₗ[R] opn V 𝔅 π} (box : IsBox b)
include box

theorem IsBox.act (q : Half M V) {U} (t : IsTest .univ U) (w) : ((ind 𝔅).obj π).ρ q (b U w).1 = (b (mv q '' U) (indRho 𝔅 π (flip q) w)).1 :=
  opn_ext_of_eq_on_big_cell fin (indRho_mem_opn q.2 (b U w).2) (b _ _).2 <| (mv q).surjective.forall.2 fun n a m => by
    rw [indRho_apply, box _ (Bd.Loc.test_image (mv q).isHomeomorph t) _ _ _ m, ← mul_assoc, cell_mv, mul_assoc, box _ t _ _ _ (mul_mem (inv_mem (flip_mem q)) m),
      (mv q).injective.mem_set_image]; rfl

variable {e : Nil M V →+ Fin g → ℚ_[p]} (ad : IsAdic p e) (nil : IsNilpotent (p : R)) {L : AddSubgroup (Nil M V)} {t : Fin g → Nil M V} (st : Tori.Std e L (.id _) t)
  (rel : ∀ n : Nil M V, (un n, 1, 1) ∈ 𝔅') {Φ : (ind 𝔅).obj π ⟶ (std (g + 1)).obj ((ind 𝔅').obj π)} (cl : ∀ f ∈ opn V 𝔅 π, ∀ s, cob (atOne Φ f) s = 0)
include ad nil st rel cl

theorem IsBox.period_act (q : Half M V) : ∃ z : ℤ, ∀ w, (period Φ t (b L w).1).1 q.1⁻¹ = z • (period Φ t (b L (indRho 𝔅 π (flip q) w)).1).1 1 := by
  let _ : AddAction (Nil M V) (GA K (M + M)) :=
    { vadd n a := un n * a
      zero_vadd a := show un _ * a = a by simp
      add_vadd _ _ a := show un _ * a = un _ * (un _ * a) by rw [AddChar.map_add_eq_mul, mul_assoc] }
  have va (n : Nil M V) (a : GA K (M + M)) : n +ᵥ a = un n * a := rfl
  have tr : Tori.IsTr (.id (Nil M V)) fun U s w => atOne Φ (b U w).1 s := by
    refine ⟨denseRange_id, fun U U' x y j => funext₂ fun s w => ?_, fun U _ => funext₂ fun s w => (ArtinSoluble.Z.K.cob_apply ..).trans (cl _ (b U w).2 s), fun n U x => funext₂ fun s w => ?_⟩
    · refine (congrArg (atOne Φ · s) (opn_ext_of_eq_on_big_cell fin (b _ w).2 (b U w + b U' w).2 fun n q m => ?_)).trans (congrFun (map_add (atOne Φ) _ _) s)
      simp only [Submodule.coe_add, Pi.add_apply, box _ x _ _ _ m, box _ y _ _ _ m, box _ (x.union y) _ _ _ m]
      exact congrFun (Set.indicator_union_of_disjoint j fun _ => w.1 q) n
    · have := (isCoch_atOne Φ).eqv _ (rel n) (b (mv ⟨_, un_mem_half n⟩ ⁻¹' U) w).1 s
      rw [box.act fin ⟨_, un_mem_half n⟩ (Kron.EulerLocalisation.test_preimage x _), Homeomorph.image_preimage, flip, (org_un_and_adj_un n).1, inv_mul_cancel, funext (mv_apply _)] at this
      simpa [org_un_and_adj_un, Kron.EulerLocalisation.T_apply, va] using this
  obtain ⟨m, nil⟩ := nil
  obtain ⟨z, h⟩ := st.dvd ad tr ad.homeo.surjective (m := m) (fun x => by simp [← Nat.cast_smul_eq_nsmul R, nil]) q.1 (Bd.Loc.test_image (mv q).isHomeomorph st.lat)
    (ts := .ofFn (adj q • t ·)) <| List.forall_mem_ofFn_iff.2 fun i => by
      conv_rhs => rw [← vadd_coe_set (show t i ∈ L from st.mem i)]
      simp only [← Set.image_vadd, Set.image_image, mv_apply, vadd_eq_add, smul_add, add_left_comm, AddMonoidHom.id_apply]
  refine ⟨z, fun w => ?_⟩
  rw [Kron.EulerLocalisation.ω_base (ts := .ofFn t) q.1 (tr.mem_Z st.lat) (List.forall_mem_ofFn_iff.2 st.mem) 1] at h
  rw [period_apply, period_apply, inv_inv, box.act fin q st.lat]
  simpa [← Kron.EulerLocalisation.kuhn_eq, Kron.kuhn_apply, va, ← Finset.smul_sum, un_adj_smul_mul] using (congrFun h (indRho 𝔅 π (flip q) w)).symm

theorem IsBox.exact [Module.Projective R (indSub 𝔅 π)] (cu : IsCut u) (cp : Cpt 𝔅) (sub : ∀ b ∈ 𝔅, b.1 ∈ Half M V) (cp' : Cpt 𝔅') (cq : IsClosed (Q : Set (GA K (M + M))))
    (le : Q ≤ Half M V) (rep : IsRep 𝔅' A) (z : ∀ w, (period Φ t (b L w).1).1 1 = 0) :
    ∃ β : (ind 𝔅).obj π ⟶ (std g).obj ((ind 𝔅').obj π), ∀ f ∈ opn V 𝔅 π, ∀ s, atOne Φ f s = cob (atOne β f) s := by
  obtain ⟨r, hr⟩ := exists_retr Q cq
  obtain ⟨P, hP⟩ := exists_linear (π := π) fin cp sub (cut u) cu.isSchwartz_cut
  replace hP (f : opn V 𝔅 π) : P f = f := Subtype.ext (opn_ext_of_eq_on_big_cell fin (P _).2 f.2 fun n q m => (hP _ n q m).trans (cu.eq f.2 n m))
  have : Module.Projective R (opn V 𝔅 π) := .of_split (opn V 𝔅 π).subtype P (LinearMap.ext hP)
  obtain ⟨ρ, hρ⟩ : ∃ ρ : Representation R Q (opn V 𝔅 π), ∀ q f, (ρ q f).1 = indRho 𝔅 π q f :=
    ⟨.subrepresentation ((indRho 𝔅 π).comp Q.subtype) _ fun q _ => indRho_mem_opn (le q.2), fun _ _ => rfl⟩
  have c := isCoch_atOne Φ
  have co : SmoothCohomology.IsCoch (g + 1) (.of ρ) (.of A) fun f => atOne Φ f.1 := ⟨fun _ _ => congrFun (map_add (atOne Φ) _ _), fun _ _ => congrFun (map_smul (atOne Φ) _ _),
    fun _ => c.len _ _ (by simp), fun _ => c.len _, fun _ => c.lc _, fun q f s => let ⟨x, m⟩ := rep.2.2 _ q.2
      (congrArg (atOne Φ · _) (hρ q f)).trans ((c.eqv _ m f.1 s).trans (rep.eq m _).symm)⟩
  let res : indSub 𝔅 π →ₗ[R] Half M V → π := .funLeft R π Subtype.val ∘ₗ (indSub 𝔅 π).subtype
  obtain ⟨E, hE⟩ : ∃ E : opn V 𝔅 π ≃ₗ[R] schwartzTensor (Nil M V) (LinearMap.range res), ∀ f z, (E f).1 z = f.1.1 (un z.2 * yy M V * z.1) := by
    let E : opn V 𝔅 π →ₗ[R] Half M V × Nil M V → π := .funLeft R π (fun z => un z.2 * yy M V * z.1.1) ∘ₗ (indSub 𝔅 π).subtype ∘ₗ (opn V 𝔅 π).subtype
    have k (f n) : (fun q => E f (q, n)) = res (cut u n f.1) := funext fun q => (cu.eq f.2 n q.2).symm
    refine ⟨.ofBijective (E.codRestrict _ fun f => mem_schwartzTensor.2 ?m) ⟨fun f f' e => Subtype.ext (opn_ext_of_eq_on_big_cell fin f.2 f'.2 fun n q m => congrArg (·.1 (⟨q, m⟩, n)) e), fun h => ?_⟩,
      fun _ _ => rfl⟩
    case m => exact ⟨funext (k f) ▸ (cu.isSchwartz_cut f.1).comp res rfl, fun n => ⟨_, (k f n).symm⟩⟩
    obtain ⟨s, m⟩ := mem_schwartzTensor.1 h.2
    refine (exists_opn_of_isSch fin cp sub (s.comp (invFun res · - invFun res 0) (sub_self _))).imp fun f e => Subtype.ext (funext fun z => (e z.2 _ z.1.2).trans ?_)
    change res (invFun res _) z.1 - res (invFun res 0) z.1 = _
    rw [invFun_eq (m z.2), invFun_eq (f := res) ⟨0, map_zero _⟩]; exact sub_zero _
  have mem (n : Nil M V) : un n ∈ Q := (rep.2.1 _ (rel n)).1
  have bd := isBd_of_period (X := .of ρ) (Y := .of A) (isRad mem cq le) ad nil
    (fun f => ((continuous_subtype_val.tendsto (1 : Q)).eventually (isSm_ind₂ 𝔅 π f.1)).mono fun q e => Subtype.ext ((hρ q f).trans e))
    ⟨fun w => by simpa using (rep.1 w).eventually_eq 1, fun n w => (rep.eq (q := unipotentInclusion mem n) (rel n) w).trans (by simp)⟩ E
    (fun n f z => by simp [hE, hρ, unipotentInclusion, sub_eq_neg_add, AddChar.map_add_eq_mul, AddChar.map_neg_eq_inv, mul_assoc]) st
    (co.frames ⟨_, continuous_subtype_val⟩ fun _ (_ : Q) => rfl) (fun f s => (cob_map _ _ s).symm.trans (cl _ f.2 _)) <| by
      rintro f _ ⟨w, rfl⟩ e
      rw [Kron.kuhn_map, opn_ext_of_eq_on_big_cell fin f.2 (b L w).2 fun n q m => by rw [box _ st.lat _ _ _ m]; exact (hE f (⟨q, m⟩, n)).symm.trans (congrFun e _)]
      simpa [unipotentInclusion] using (period_apply Φ t _ 1).symm.trans (z w)
  obtain ⟨ψ, h, e⟩ := co.isBd_of_frames (fun f => cl _ f.2) _ r (fun _ _ => rfl) hr bd
  obtain ⟨β, -, k⟩ := rep.extend cp' (isSm_ind₂ 𝔅 π) hr (fun s => ⟨⟨(ψ · s), (h.add · · s)⟩, (h.smul · · s)⟩ ∘ₗ P) (fun _ => h.nil _) (fun _ => h.len _) fun _ => h.lc _
  refine ⟨β, fun f m s => (e ⟨f, m⟩ s).trans (congrArg (cob · s) ((k f fun q s => ?_).trans (congrArg ψ (hP ⟨f, m⟩))).symm)⟩
  change ψ (P (indRho 𝔅 π q f)) _ = A q (ψ (P f) s)
  rw [← hρ q ⟨f, m⟩, hP, hP ⟨f, m⟩]; exact h.eqv ..

end ArtinAllFields.EF.RankInduction₂.UnipotentRadical₂.BigCellCochains
