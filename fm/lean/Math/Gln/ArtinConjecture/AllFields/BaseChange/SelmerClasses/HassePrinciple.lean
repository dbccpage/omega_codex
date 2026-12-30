import Gln.ArtinConjecture.AllFields.BaseChange.Units.KummerClasses
import Gln.ArtinConjecture.AllFields.BaseChange.ConicCount.JacobiFormula
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Selmer.LocalInvariant
noncomputable section
namespace ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
open ArtinSoluble Iwasawa Fld IsLocalRing
open scoped Matrix
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S T : F.Lev} {A R R' Ω : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CommRing R'] [Algebra A R'] [Field Ω] [Algebra A Ω] {w : Place p} {Z : Set (Place p)}
set_option linter.unusedSectionVars false
open Function
variable {X Y : Type} [AddCommGroup X] [AddCommGroup Y]

theorem eq_of_forms (hX : ∀ x : X, p • x = 0) {x y : X} (h : ∀ l : X →+ ZMod p, l x = l y) : x = y :=
  have := AddCommGroup.zmodModule hX
  Module.eval_apply_injective (ZMod p) (LinearMap.ext fun l => h l.toAddMonoidHom)

variable (S) in
structure Two (f : F.G → F.G → X) : Prop where
  eq : ∀ a b c, f (a * b) c + f a b = f b c + f a (b * c)
  unr : ∀ a, ∀ j ∈ inertiaOff F.G S.set, f a j = 0 ∧ f j a = 0

theorem Two.map {f : F.G → F.G → X} (h : Two S f) (l : X →+ Y) : Two S fun a b => l (f a b) :=
  ⟨fun a b c => by simp only [← map_add, h.eq], fun a j k => by simp [h.unr a j k]⟩

theorem Two.unram {f : F.G → F.G → X} (h : Two S f) (H) (w) (hw : w ∉ S) : Dual.Unram2 H w f := fun a b j _ _ hj => by
  have r j (m : j ∈ inertiaOff F.G S.set) : f a (b * j) = f a b := by simpa [h.unr _ j m] using (h.eq a b j).symm
  refine ⟨?_, r j ⟨w, hw, hj⟩⟩
  rw [← r (b⁻¹ * j * b⁻¹⁻¹) ⟨_, (S.smul_mem_iff b⁻¹.2).not.2 hw, Place.conj_mem_I_smul.2 hj⟩]
  simpa [h.unr _ j ⟨w, hw, hj⟩, mul_assoc] using h.eq a j b

def Bounds (f : F.G → F.G → X) (w : Place p) (u : F.G → X) : Prop := ∀ a b : F.G, ↑a ∈ w.D → ↑b ∈ w.D → u (a * b) = u a + u b + f a b

theorem exists_place (hw : w ∈ S) : ∃ (v : S.primes) (y : F.G), w = y.1 • v.1.place :=
  ⟨⟨F.prime w, S.prime_mem_primes.2 hw⟩, ⟨_, F.mover_mem w⟩⁻¹, eq_inv_smul_iff.2 (F.mover_smul w)⟩

theorem smooth_two {f : F.G → F.G → X} (h : IsLocallyConstant (uncurry f)) : DiscreteCohomology.SmoothOn₂ ⊤ f := by
  have := isCompact_univ.eventually_forall_of_forall_eventually (x₀ := ((1, 1) : F.G × F.G)) (P := fun u a => uncurry f (a * u) = uncurry f a) fun a _ =>
    (((h.comp_continuous (continuous_snd.mul continuous_fst)).comp₂ (h.comp_continuous continuous_snd) (· = ·)) {P | P}).mem_nhds
      (congrArg (uncurry f) (mul_one a))
  rw [nhds_prod_eq, Filter.eventually_prod_self_iff'] at this
  obtain ⟨t, ht, k⟩ := this
  obtain ⟨s, hs, le⟩ := (mem_nhds_subtype _ _ _).1 ht
  obtain ⟨M, hM⟩ := GaloisSeq.exists_field_subset hs
  exact ⟨⟨M.field, inferInstance⟩, fun a b u v _ _ _ _ hu hv => k u (le (hM hu)) v (le (hM hv)) (a, b) trivial⟩

theorem hasse_zmod (s : Surjective S.art) {f : F.G → F.G → ZMod p} (h : Two S f) (c : IsLocallyConstant (uncurry f))
    (l : ∀ v : S.primes, ∃ u, IsLocallyConstant u ∧ Bounds f v.1.place u) :
    ∃ e, IsLocallyConstant e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧ ∀ a b, e (a * b) = e a + e b + f a b := by
  obtain ⟨u, u1, u2, u3⟩ := Dual.hasse_level (c := f) (UnitsAndCharacters.complex F) S.isLevel (UnitsAndCharacters.isDual (F := F) (N := p)) (fun _ _ _ _ _ => rfl)
    (fun η m k => by
      rw [UnitsAndCharacters.art_surjective_iff_homs_eq_zero.1 s η (UnitsAndCharacters.homs_iff_mu.2 m) fun w hw => UnitsAndCharacters.mem_B1_tr.1 (UnitsAndCharacters.mu_p (F := F) ▸ k w hw)]; exact zero_mem _)
    ⟨smooth_two c, fun a b c _ _ _ => h.eq a b c⟩ (h.unram ⊤) fun w hw => by
      obtain ⟨v, y, rfl⟩ := exists_place (S := S) hw
      obtain ⟨u, cu, hu⟩ := l v
      have c1 := c.continuous; have c2 := cu.continuous
      obtain ⟨U, hU⟩ := smooth_two (f := fun g _ => f g y - u (y⁻¹ * g * y) - f y (y⁻¹ * g * y)) ((IsLocallyConstant.iff_continuous _).2 (by fun_prop))
      refine ⟨fun g => f g y - u (y⁻¹ * g * y) - f y (y⁻¹ * g * y), ⟨U, fun a u _ _ k => hU a a u u trivial trivial trivial trivial k k⟩, fun a b ha hb => ?_⟩
      have e0 := hu (y⁻¹ * a * y) (y⁻¹ * b * y) (Place.mem_D_smul.1 ha) (Place.mem_D_smul.1 hb)
      have e1 := h.eq y (y⁻¹ * a * y) (y⁻¹ * b * y)
      have e2 := h.eq a y (y⁻¹ * b * y)
      simp only [mul_assoc, mul_inv_cancel_left, UnitsAndCharacters.tr_apply] at e0 e1 e2 ⊢
      linear_combination e1 - e2 + h.eq a b y - e0
  simp only [UnitsAndCharacters.tr_apply] at u3
  refine ⟨fun g => -u g, (IsLocallyConstant.iff_continuous _).2 (.neg ((UnitsAndCharacters.continuous_of_smooth u1).comp
    (continuous_inclusion (le_inf le_top (le_refl F.G))))), fun g ⟨w, a, b⟩ => ?_, fun a b => by rw [u3]; ring⟩
  linear_combination u3 1 g - (h.unr 1 g ⟨w, a, b⟩).1 - u2 w a 1 g b

theorem exists_basis (S : F.Lev) : ∃ G₀ : Set F.G, (∀ e : F.G → ZMod p, ∃ η ∈ S.homs (ZMod p), ∀ g ∈ G₀, η g = e g) ∧
    ∀ η ∈ S.homs (ZMod p), (∀ g ∈ G₀, η g = 0) → η = 0 := by
  have B := Module.finBasis (ZMod p) (S.homs (ZMod p))
  obtain ⟨g, hg⟩ := (Near.linearIndependent_iff_minor fun i => (B i).1).1 (B.linearIndependent.map' _ (Submodule.ker_subtype _))
  have k c j : (B.equivFun.symm c).1 (g j) = (c ᵥ* Matrix.of fun i j => (B i).1 (g j)) j := by simp [Matrix.vecMul, dotProduct]
  refine ⟨.range g, fun e => ?_, fun η m h => ?_⟩
  · obtain ⟨c, hc⟩ := Matrix.vecMul_surjective_iff_isUnit.2 ((Matrix.isUnit_iff_isUnit_det _).2 hg.isUnit) (e ∘ g)
    exact ⟨_, (B.equivFun.symm c).2, Set.forall_mem_range.2 fun j => (k c j).trans (congrFun hc j)⟩
  · obtain ⟨c, hc⟩ := B.equivFun.symm.surjective ⟨η, m⟩
    obtain rfl : c = 0 := Matrix.eq_zero_of_vecMul_eq_zero hg (funext fun j => by rw [← k, hc]; exact h _ ⟨j, rfl⟩)
    have h0 : (⟨η, m⟩ : S.homs (ZMod p)) = 0 := hc.symm.trans B.equivFun.symm.map_zero
    exact congrArg Subtype.val h0

variable [Module A X] {f : F.G → F.G → X}

theorem quot_killed (hX : ∀ x : X, p • x = 0) (N : Submodule A X) : ∀ y : X ⧸ N, p • y = 0 :=
  N.mkQ_surjective.forall.2 fun x => by rw [← map_nsmul, hX, map_zero]

open Tate in
theorem hasse_finite [Module.Finite A X] (hX : ∀ x : X, p • x = 0) (s : Surjective S.art) (h : Two S f) (c : IsCont A (uncurry f))
    (l : ∀ v : S.primes, ∃ u, IsCont A u ∧ Bounds f v.1.place u) :
    ∃ e, IsCont A e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧ ∀ a b, e (a * b) = e a + e b + f a b := by
  classical
  obtain ⟨G₀, g1, g2⟩ := exists_basis S
  have disc {Y : Type} [AddCommGroup Y] [Module A Y] (hY : ∀ y : Y, p • y = 0) {n} (k : Killed A Y n) (π : X →ₗ[A] Y) :
      ∃ e, IsLocallyConstant e ∧ (∀ g ∈ inertiaOff F.G S.set ∪ G₀, e g = 0) ∧ ∀ a b, e (a * b) = e a + e b + π (f a b) := by
    have := AddCommGroup.zmodModule hY
    have B := Module.Basis.ofVectorSpace (ZMod p) Y
    have lc := (c.map π).isLocallyConstant k
    choose e e1 e2 e3 using fun i => hasse_zmod (f := fun a b => B.repr (π (f a b)) i) s (h.map ((B.coord i).toAddMonoidHom.comp π.toAddMonoidHom))
      (lc.comp (B.repr · i)) fun v => let ⟨u, a, b⟩ := l v; ⟨_, ((a.map π).isLocallyConstant k).comp (B.repr · i), fun x y hx hy => by simp [b x y hx hy]⟩
    choose η m hη using fun i => g1 (e i)
    simp only [S.mem_homs_zmod] at m
    let t := lc.range_finite.toFinset.biUnion fun y => (B.repr y).support
    refine ⟨∑ i ∈ t, fun g => (e i g - η i g) • B i, Finset.sum_induction _ IsLocallyConstant (fun _ _ a b => a.add b) .zero fun i _ =>
      (e1 i).comp₂ ((IsLocallyConstant.iff_continuous _).2 (m i).2.1) fun a b => (a - b) • B i, ?_, fun a b => ?_⟩
    · rintro g (⟨w, a, b⟩ | a)
      · simp [e2 _ g ⟨w, a, b⟩, (m _).2.2 w a g b]
      · simp [hη _ g a]
    rw [← B.linearCombination_repr (π _), Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset (s := t) _
      (fun i hi => Finset.mem_biUnion.2 ⟨_, lc.range_finite.mem_toFinset.2 ⟨(a, b), rfl⟩, by exact hi⟩) _ (by simp)]
    simp only [Finset.sum_apply, ← Finset.sum_add_distrib, ← add_smul, e3, (m _).1]
    exact Finset.sum_congr rfl fun _ _ => by congr 1; ring
  let N (n : ℕ) : Submodule A X := Ring.jacobson A ^ n • ⊤
  choose e e1 e2 e3 using fun n => disc (quot_killed hX (N n)) (killed_quot A X n) (N n).mkQ
  have comp g {m n} (le : m ≤ n) : AdicCompletion.transitionMap (Ring.jacobson A) X le (e n g) = e m g := eq_of_forms (quot_killed hX _) fun l =>
    sub_eq_zero.1 <| congrFun (g2 (fun g => l (AdicCompletion.transitionMap (Ring.jacobson A) X le (e n g)) - l (e m g))
      (S.mem_homs_zmod.2 ⟨fun a b => by simp only [e3, map_add, N, Submodule.factor_mk]; ring,
        ((e1 n).comp₂ (e1 m) fun a b => l (AdicCompletion.transitionMap (Ring.jacobson A) X le a) - l b).continuous,
        fun w a g b => by simp [e2 _ g (.inl ⟨w, a, b⟩)]⟩) fun g a => by simp [e2 _ g (.inr a)]) g
  choose L hL using fun g => AdicCompletion.of_surjective (Ring.jacobson A) X ⟨(e · g), comp g⟩
  replace hL g n : (N n).mkQ (L g) = e n g := congrArg (·.1 n) (hL g)
  have ext {x y : X} (k : ∀ n, (N n).mkQ x = (N n).mkQ y) : x = y := (IsHausdorff.eq_iff_smodEq (I := Ring.jacobson A)).2 k
  exact ⟨L, isCont_iff_of_finite.2 fun n g => ((e1 n).eventually_eq g).mono fun a k => (Submodule.Quotient.eq _).1 ((hL a n).trans (k.trans (hL g n).symm)),
    fun g k => ext fun n => (hL g n).trans (e2 n g (.inl k)), fun a b => ext fun n => by simp only [map_add, hL, e3]⟩

theorem hasse (hX : ∀ x : X, p • x = 0) (s : Surjective S.art) (h : Two S f) (c : IsCont A (uncurry f))
    (l : ∀ v : S.primes, ∃ u, IsCont A u ∧ Bounds f v.1.place u) :
    ∃ e, IsCont A e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧ ∀ a b, e (a * b) = e a + e b + f a b := by
  choose u cu hu using l
  obtain ⟨N, fg, m1, m2⟩ : ∃ N : Submodule A X, N.FG ∧ (∀ a b, f a b ∈ N) ∧ ∀ v g, u v g ∈ N :=
    ⟨_, c.fg_span.sup (Submodule.fg_iSup _ fun v => (cu v).fg_span), fun a b => Submodule.mem_sup_left (Submodule.subset_span ⟨(a, b), rfl⟩),
      fun v g => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem v (Submodule.subset_span ⟨g, rfl⟩))⟩
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨e, e1, e2, e3⟩ := hasse_finite (A := A) (X := N) (f := fun a b => ⟨_, m1 a b⟩) (fun x => Subtype.ext (hX x)) s
    ⟨fun a b c => Subtype.ext (h.eq a b c), fun a j k => by simp [h.unr a j k]⟩ (.of_injective N.subtype N.injective_subtype c)
    fun v => ⟨fun g => ⟨_, m2 v g⟩, .of_injective N.subtype N.injective_subtype (cu v), fun a b x y => Subtype.ext (hu v a b x y)⟩
  exact ⟨_, e1.map N.subtype, fun g k => by simp [e2 g k], fun a b => by simp [e3]⟩

open Tate in
theorem cinv_eq_of_forall_dual (hX : ∀ x : X, p • x = 0) {c : Loc F.G w → Loc F.G w → X} (h : IsTateTwistTwoCocycle A c) {y : X}
    (H : ∀ l : X →+ ZMod p, Dual.inv w (fun a b : F.G => l (c (toD a) (toD b))) = l y) : localInvariantCoeff A c = y := by
  obtain ⟨N, fg, m1, m2⟩ : ∃ N : Submodule A X, N.FG ∧ (∀ a b, c a b ∈ N) ∧ y ∈ N :=
    ⟨_, h.cont.fg_span.sup (Submodule.fg_span_singleton y), fun a b => Submodule.mem_sup_left (Submodule.subset_span ⟨(a, b), rfl⟩),
      Submodule.mem_sup_right (Submodule.mem_span_singleton_self y)⟩
  have := Module.Finite.iff_fg.2 fg
  have retr {Y : Type} [AddCommGroup Y] (i : Y →+ X) (hi : Injective i) : ∃ r : X →+ Y, ∀ y, r (i y) = y := by
    have := AddCommGroup.zmodModule hX
    have := AddCommGroup.zmodModule (n := p) fun y : Y => hi (by rw [map_nsmul, hX, map_zero])
    obtain ⟨r, hr⟩ := (i.toZModLinearMap p).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hi)
    exact ⟨r.toAddMonoidHom, LinearMap.congr_fun hr⟩
  obtain ⟨r, hr⟩ := retr N.subtype.toAddMonoidHom N.injective_subtype
  replace hr {x} (m : x ∈ N) : r x = ⟨x, m⟩ := hr ⟨x, m⟩
  refine ((h.cod m1).localInvariant_map N.subtype).trans (congrArg N.subtype (a₂ := ⟨y, m2⟩) ((IsHausdorff.eq_iff_smodEq (I := Ring.jacobson A)).2 fun n => ?_))
  have k := killed_quot A N n
  obtain ⟨α, a1, a2⟩ := k.twist F.K h.p_mem
  refine ((h.cod m1).hasInv _ (Submodule.mkQ _) n k).symm.trans (eq_of_forms (p := p) (quot_killed (fun x => Subtype.ext (hX x.1)) _) fun l => ?_)
  rw [dinv, ← Dual.inv_map a1 (UnitsAndCharacters.PP.tors p) l (((h.cod m1).map (Submodule.mkQ _)).mem_Z2 k a2)]
  have := H (l.comp ((Submodule.mkQ _).toAddMonoidHom.comp r))
  simp only [AddMonoidHom.comp_apply, hr m2, hr (m1 _ _)] at this
  exact this

theorem exists_local [CharP R p] (v : F.Prime) {ϑ : F.G → R} (c : IsCont A ϑ) (h : ∀ a b : F.G, ↑a ∈ v.place.D → ↑b ∈ v.place.D → ϑ (a * b) = ϑ a + ϑ b) :
    ∃ θ ∈ UnitsAndCharacters.Ch v.H R, ∀ g : F.G, ↑g ∈ v.place.D → θ (cl _ _ g) = ϑ g := by
  let φ : v.D →* Multiplicative R := .mk' (fun g => .ofAdd (ϑ (Tate.toK g))) fun a b => h (Tate.toK a) (Tate.toK b) a.2.1 b.2.1
  obtain ⟨N, fg, -, k⟩ := c.comp (f := fun g : v.D => Tate.toK g) (continuous_inclusion (inf_le_right : v.D ≤ F.G))
  refine ⟨_, UnitsAndCharacters.toAdd_hom_mem_Ch (G := v.H) (QuotientGroup.lift (clKer v.D .univ) φ fun g hg => IsCont.krull fg (x := ϑ (Tate.toK g)) fun n => ?_), fun g hg => by
    rw [cl_of_mem (K := v.D) ⟨hg, g.2⟩]; rfl⟩
  refine Subgroup.mem_sInf.1 hg ((Ring.jacobson A ^ n • N).toAddSubgroup.toSubgroup.comap φ) ⟨Subgroup.isOpen_of_mem_nhds _ ((k n 1).mono fun a m => ?_),
    (Abelianization.commutator_subset_ker φ).trans (Subgroup.ker_le_comap _ _), ⟨1, fun a => Subgroup.ker_le_comap _ _ ?_⟩, by simp⟩
  · exact (Submodule.sub_mem_iff_left _ (by convert Submodule.zero_mem _; exact φ.map_one)).1 m
  · exact (map_pow φ _ _).trans (Multiplicative.toAdd.injective (by simp))

end ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers
