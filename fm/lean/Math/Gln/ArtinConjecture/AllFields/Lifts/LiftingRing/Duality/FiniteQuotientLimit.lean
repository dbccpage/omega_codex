import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Duality.Obstruction
import Gln.ArtinConjecture.AllFields.GaloisPoints.GeneratorsRelations.Cohomology
import Gln.ArtinConjecture.AllFields.GaloisPoints.LargeLevels
noncomputable section
open scoped Classical
namespace ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality
open ArtinSoluble ArtinSoluble.CA Gal DiscreteCohomology Dual AppS IsLocalRing Function Filter Topology
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A N T : Type} [CommRing A] [AddCommGroup N] [Module A N]
  {π : Representation A F.G N} {H : Subgroup (𝔾 p)} {c : F.G → F.G → N} {J : Finset F.Prime} {s : A} {n : ℕ}

theorem pmul_eps (t : ∀ m : N, p ^ 1 • m = 0) (g : F.G) (m : N) : pmul (eps p g : ℤ_[p]) m = m := by
  rw [pmul_eq_of_cast t (k := 1), one_smul]
  have : (eps p g : ℤ_[p]) - 1 ∈ RingHom.ker (PadicInt.toZModPow 1) := by
    rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton, pow_one]; exact F.mu g g.2
  simpa [sub_eq_zero] using this

variable (S J π) in
structure IsSel {Φ Y : Type} [AddCommGroup Y] [FunLike Φ N Y] (y : F.G → Φ) : Prop where
  mul : ∀ g h x, y (g * h) x = y g x + y h (π g⁻¹ x)
  unr : ∀ g ∈ inertiaOff F.G S.set, ∀ x, y g x = 0
  loc : ∀ v ∈ S.primes \ J, ∃ m : Φ, ∀ g ∈ Dec v, ∀ x, y g x = m (π g⁻¹ x) - m x

variable (S J) in
def Test (N₀ : Submodule A N) (g : F.G) (x : N) : Prop := x ∈ N₀ ∨ ∃ v ∈ S.primes \ J, g ∈ Dec v

variable (S J π s) in
def Kills (N₀ : Submodule A N) : Prop := ∀ (Y : Type) [AddCommGroup Y] [Module A Y] (y : F.G → N →ₗ[A] Y), IsLocallyConstant y → IsSel S π J y →
  ∃ m : N →ₗ[A] Y, ∀ g x, Test S J N₀ g x → y g (s • x) = m (π g⁻¹ x) - m x

variable (π H c) in
def Sol (x : F.G → N) : Prop := SmoothOn H x ∧ ∀ a b : F.G, ↑a ∈ H → ↑b ∈ H → c a b = π a (x b) - x (a * b) + x a

theorem Sol.sub {x y} (h : Sol π H c x) (k : Sol π H c y) : x - y ∈ Z1 π H := ⟨h.1.comp₂ k.1 (· - ·), fun a b ha hb => by
  simp only [Pi.sub_apply, map_sub]; linear_combination (norm := abel) h.2 a b ha hb - k.2 a b ha hb⟩

theorem finite_global (gM : SelmerObstruction.Good 1 S.set π) (hc : c ∈ Z2 π ⊤) (hl : ∀ w ∉ S.set, Unram2 ⊤ w c) {t : F.Prime → F.G → N}
    (ht : ∀ v ∈ S.primes, Sol π v.place.D c (t v)) (le : J ⊆ S.primes) {N₀ : Submodule A N} (aug : ∀ g x, π g x - x ∈ N₀) (mc : ∀ g h, c g h ∈ N₀)
    (mt : ∀ v ∈ J, ∀ g ∈ Dec v, t v g ∈ N₀) (kill : ∀ y : F.G → N →+ ZMod (p ^ 1), IsLocallyConstant y → IsSel S π J y →
      ∃ m : N →+ ZMod (p ^ 1), ∀ g x, Test S J N₀ g x → y g (s • x) = m (π g⁻¹ x) - m x) :
    ∃ x, Sol π ⊤ (fun a b => s • c a b) x ∧ (∀ i ∈ inertiaOff F.G S.set, ∀ g, x (g * i) = x g) ∧ ∀ v ∈ J, ∃ m, ∀ g ∈ Dec v, s • t v g - x g = π g m - m := by
  obtain ⟨π', dM⟩ := exists_dual gM.isFin gM.tors
  obtain ⟨I, _, ξ₀, j, r, u, gI, ej, rj, su, lu, du⟩ := gM.efface S.isLevel hc hl
  obtain ⟨Q, _, q, sq, zq⟩ : ∃ (Q : Type) (_ : AddCommGroup Q) (q : N →+ Q), Surjective q ∧ ∀ x, q x = 0 ↔ x ∈ N₀ :=
    ⟨_, _, N₀.mkQ.toAddMonoidHom, N₀.mkQ_surjective, fun _ => Submodule.Quotient.mk_eq_zero _⟩
  have eq (g x) : q (π g x) = q x := by rw [← sub_eq_zero, ← map_sub, zq]; exact aug g x
  have := gM.finite
  obtain ⟨ξ, gX, hξ⟩ := gI.prod (ξ := .trivial ℤ F.G Q) ⟨.of_surjective _ sq, fun _ => ⟨default, fun _ _ => rfl⟩,
    sq.forall.2 fun x => by rw [← map_nsmul, gM.tors, map_zero], fun _ _ _ _ _ => rfl⟩
  obtain ⟨ξ', dI⟩ := exists_dual gX.isFin gX.tors
  have e := pmul_eps (F := F) (N := ZMod (p ^ 1)) fun m => by rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  have hπ' (g y x) : π' g y x = y (π g⁻¹ x) := by simpa [e] using dM.equiv g (π g⁻¹ x) y
  have hξ' (g y x) : ξ' g y x = y (ξ g⁻¹ x) := by simpa [e] using dI.equiv g (ξ g⁻¹ x) y
  refine (SelmerObstruction.map_obstruction (E.complex.mono F.le) S.isLevel (isReps S) dM gM (fun v => if v.1 ∈ J then B1 π v.1.place.D else Z1 π v.1.place.D)
    (fun v => by split_ifs <;> simp [B1_le_Z1 gM.smooth]) (DistribSMul.toAddMonoidHom N s) (fun g m => ((π g).map_smul s m).symm) (t ·)
    (fun v => (ht v v.2).1) (fun v => (ht v v.2).2) gX dI (j.prod q) (r.comp (.fst _ _)) (u ·, 0) (fun g m => by simp [hξ, ej, eq]) rj
    (su.comp₂ su fun a _ => (a, 0)) (fun w hw a g hg => by simp only [lu w hw a g hg]) (fun a b => by simp [hξ, du, zq, mc]) fun y hy o => ?_).imp
    fun x ⟨a, b, e, l⟩ => ⟨⟨a, fun a b _ _ => e a b⟩, fun i ⟨w, hw, hi⟩ g => b w hw g i hi, fun v hv => by have := l ⟨v, le hv⟩; rwa [if_pos hv] at this⟩
  have sel : IsSel S π J y := by
    refine ⟨fun g h x => by rw [hy.1.2 g h trivial trivial, ← hπ']; rfl, fun g ⟨w, hw, hg⟩ x => by rw [hy.2 w hw g hg]; rfl, fun v hv => ?_⟩
    rw [Finset.mem_sdiff] at hv
    have z : y ∈ Z1 π' v.place.D := Z1_anti le_top hy.1
    obtain ⟨m, hm⟩ := mem_B1_of_pair dM.flip z fun x hx => by rw [pair_flip dM.toIsPairing hx z, o ⟨v, hv.1⟩ x (by rwa [if_neg hv.2]), neg_zero]
    exact ⟨m, fun g hg x => by rw [hm g hg, ← hπ']; rfl⟩
  obtain ⟨m, hm⟩ := kill y (Pres.lc_of_smoothOn hy.1.1 id continuous_id fun _ => trivial) sel
  obtain ⟨d, bd, ud, hd⟩ : ∃ d ∈ B1 ξ' ⊤, (∀ w ∉ S.set, ∀ g : F.G, ↑g ∈ w.I → d g = 0) ∧ ∀ g x, d g (j x, q x) = m (π g⁻¹ x) - m x :=
    let b := m.comp (r.comp (.fst I Q))
    ⟨fun g => ξ' g b - b, ⟨b, fun _ _ => rfl⟩, fun w hw g hg => sub_eq_zero.2 (AddMonoidHom.ext fun x => by rw [hξ', gX.unram w hw g⁻¹ (inv_mem hg)]),
      fun g x => by simp [b, hξ', hξ, ← ej, rj]⟩
  have this (g) : ∃ z : Q →+ ZMod (p ^ 1), ∀ x, z (q x) = y g (s • x) - d g (j x, q x) :=
    ⟨q.liftOfSurjective sq ⟨(y g).comp (DistribSMul.toAddMonoidHom N s) - (d g).comp (j.prod q),
      fun x h => sub_eq_zero.2 ((hm g x (.inl ((zq x).1 h))).trans (hd g x).symm)⟩, by simp⟩
  choose z hz using this
  have zd := B1_le_Z1 dI.right.smooth bd
  have ext {a b : I × Q →+ ZMod (p ^ 1)} (h : ∀ i x, a (i, q x) = b (i, q x)) : a = b := AddMonoidHom.ext (Prod.forall.2 fun i => sq.forall.2 (h i))
  refine ⟨d + fun g => (z g).comp (.snd _ _), add_mem ⟨zd, ud⟩ ⟨⟨(hy.1.1.comp₂ zd.1 Prod.mk).imp fun U h a g ha hg hU => ext fun i x => ?_,
    fun a b _ _ => ext fun i x => ?_⟩, fun w hw g hg => ext fun i x => by simp [hz, ud w hw g hg, hy.2 w hw g hg]⟩, fun g x => by simp [hz],
    d, bd, fun v a b ha hb => ?_⟩
  · simp [hz, Prod.mk.inj (h a g ha hg hU)]
  · have : z (a * b) (q x) = z a (q x) + z b (q (π a⁻¹ x)) := by simp [hz, hd, sel.mul]; abel
    simpa [hξ', hξ, eq] using this
  · have := hm b (t v a) ((em (v.1 ∈ J)).imp (mt v · a ha) fun h => ⟨v, Finset.mem_sdiff.2 ⟨v.2, h⟩, hb⟩)
    simp [hz, hd, this]

variable (A N n) in
abbrev JacobsonPowQuotient : Type := N ⧸ (Ring.jacobson A ^ n • ⊤ : Submodule A N)

variable (A n) in
def red : N →ₗ[A] JacobsonPowQuotient A N n := Submodule.mkQ _

variable (π n) in
def qt : Representation A F.G (JacobsonPowQuotient A N n) := π.quotient _ fun _ => Submodule.smul_top_le_comap_smul_top _ _

theorem red_act (g x) : red A n (π g x) = qt π n g (red A n x) := rfl
theorem red_surj : Surjective (red A n : N →ₗ[A] _) := Submodule.mkQ_surjective _

theorem jacobsonPowQuotient_map_equivariant {m} {φ : JacobsonPowQuotient A N m →ₗ[A] JacobsonPowQuotient A N n} (e : ∀ x, φ (red A m x) = red A n x) (g) : ∀ x, φ (qt π m g x) = qt π n g (φ x) :=
  red_surj.forall.2 fun x => by rw [← red_act, e, e, red_act]

theorem Sol.map {m x} (h : Sol (qt π m) H (fun a b => s • red A m (c a b)) x) {φ : JacobsonPowQuotient A N m →ₗ[A] JacobsonPowQuotient A N n} (e : ∀ x, φ (red A m x) = red A n x) :
    Sol (qt π n) H (fun a b => s • red A n (c a b)) fun g => φ (x g) :=
  ⟨h.1.comp₂ h.1 fun a _ => φ a, fun a b ha hb => by simpa only [map_add, map_sub, map_smul, e, jacobsonPowQuotient_map_equivariant e] using congrArg φ (h.2 a b ha hb)⟩

theorem Kills.qt {N₀} (h : Kills S π J s N₀) [AddCommGroup T] (y : F.G → JacobsonPowQuotient A N n →+ T) (lc : IsLocallyConstant y) (sel : IsSel S (qt π n) J y) :
    ∃ m : JacobsonPowQuotient A N n →+ T, ∀ g x, Test S J (N₀.map (red A n)) g x → y g (s • x) = m (qt π n g⁻¹ x) - m x := by
  let Y := A ⧸ Ring.jacobson A ^ n →+ T
  let _ : Module A Y := Module.compHom Y (show A →+* Aᵈᵐᵃ from (RingEquiv.toOpposite A).toRingHom)
  let Ψ (φ : JacobsonPowQuotient A N n →+ T) : N →ₗ[A] Y := ⟨⟨fun x => .mk' (fun r => φ (r • red A n x)) (by simp [add_smul]), fun _ _ => AddMonoidHom.ext (by simp [Y])⟩,
    fun a x => AddMonoidHom.ext fun r => congrArg φ (show r • red A n (a • x) = (a • r) • red A n x by rw [map_smul, smul_assoc, smul_comm])⟩
  have ext {a b : Y} (h : ∀ r, a (Ideal.Quotient.mk _ r) = b (Ideal.Quotient.mk _ r)) : a = b := AddMonoidHom.ext (Ideal.Quotient.mk_surjective.forall.2 h)
  have val (φ x r) : Ψ φ x (Ideal.Quotient.mk _ r) = φ (r • red A n x) := rfl
  obtain ⟨m, hm⟩ := h Y (fun g => Ψ (y g)) (lc.comp Ψ) ⟨fun g h x => ext fun r => by rw [AddMonoidHom.add_apply, val, val, val, sel.mul, LinearMap.map_smul, red_act],
    fun g hg x => ext fun r => sel.unr g hg _, fun v hv => (sel.loc v hv).elim fun m e =>
      ⟨Ψ m, fun g hg x => ext fun r => by rw [AddMonoidHom.sub_apply, val, val, val, e g hg, LinearMap.map_smul, red_act]⟩⟩
  obtain ⟨m', e⟩ : ∃ m' : JacobsonPowQuotient A N n →ₗ[A] Y, ∀ x, m' (red A n x) = m x := ⟨Submodule.liftQ _ m (Submodule.smul_le.2 fun a ha x _ => (m.map_smul a x).trans
    (ext fun r => (congrArg (m x) (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mul_mem_right r _ ha))).trans (m x).map_zero)), fun _ => rfl⟩
  refine ⟨m'.toAddMonoidHom.flip (Ideal.Quotient.mk _ 1), fun g x t => ?_⟩
  obtain ⟨x, t', rfl⟩ : ∃ z, Test S J N₀ g z ∧ red A n z = x := t.elim (fun ⟨z, a, b⟩ => ⟨z, .inl a, b⟩) fun t => (red_surj x).imp fun _ e => ⟨.inr t, e⟩
  have := DFunLike.congr_fun (hm g x t') (Ideal.Quotient.mk _ 1)
  rwa [val, one_smul, ← e, ← e] at this

variable [Module.Finite A N]

theorem cont_iff [TopologicalSpace T] {h : T → N} : IsCont A h ↔ ∀ n, IsLocallyConstant fun t => red A n (h t) := by
  simp only [isCont_iff_of_finite, IsLocallyConstant.iff_eventually_eq, red, Submodule.mkQ_apply, Submodule.Quotient.eq]

theorem smooth₂ (cl : IsClosed (H : Set (𝔾 p))) (h : IsCont A fun g : H.subgroupOf F.G × H.subgroupOf F.G => c g.1 g.2) :
    SmoothOn₂ H fun a b => red A n (c a b) := by
  have : CompactSpace (H.subgroupOf F.G) := isCompact_iff_compactSpace.1 (cl.preimage continuous_subtype_val).isCompact
  have unif {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] {f : G → JacobsonPowQuotient A N n} (h : IsLocallyConstant f) :
      ∀ᶠ u in 𝓝 1, ∀ a ∈ Set.univ, f (a * u) = f a := isCompact_univ.eventually_forall_of_forall_eventually fun a _ =>
    (((h.comp_continuous (continuous_snd.mul continuous_fst)).comp₂ (h.comp_continuous continuous_snd) Eq) {P | P}).mem_nhds (congrArg f (mul_one a))
  have := unif (cont_iff.1 h n)
  rw [Prod.one_eq_mk, nhds_prod_eq, eventually_prod_self_iff', nhds_induced, nhds_induced] at this
  obtain ⟨V, ⟨_, ⟨W, hW, l₁⟩, l₂⟩, e⟩ := this
  obtain ⟨W, l₀, o, one⟩ := mem_nhds_iff.1 hW
  obtain ⟨U, l⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one o one
  exact ⟨U, fun a b u v ha hb hu hv uU vU => e ⟨u, hu⟩ (l₂ (l₁ (l₀ (l uU)))) ⟨v, hv⟩ (l₂ (l₁ (l₀ (l vU)))) (⟨a, ha⟩, ⟨b, hb⟩) trivial⟩

theorem smooth₁ (cl : IsClosed (H : Set (𝔾 p))) {u : F.G → N} (h : IsCont A fun g : H.subgroupOf F.G => u g) : SmoothOn H fun a => red A n (u a) :=
  (smooth₂ (c := fun a _ => u a) (n := n) cl (h.comp continuous_fst)).imp fun _ h a u ha hu m => h a a u u ha ha hu hu m m

variable (π c) in
def Cyc (D : Subgroup F.G) : Prop := (IsCont A fun g : D × D => c g.1 g.2) ∧ ∀ g ∈ D, ∀ h ∈ D, ∀ l ∈ D, c (g * h) l + c g h = π g (c h l) + c g (h * l)
variable (π c) in
def Bd (D : Subgroup F.G) (u : F.G → N) : Prop := (IsCont A fun g : D => u g) ∧ ∀ g ∈ D, ∀ h ∈ D, c g h = π g (u h) - u (g * h) + u g

theorem Cyc.mem (cl : IsClosed (H : Set (𝔾 p))) (h : Cyc π c (H.subgroupOf F.G)) (n) : (fun a b => red A n (c a b)) ∈ Z2 (qt π n) H :=
  ⟨smooth₂ cl h.1, fun a b l ha hb hl => congrArg (red A n) (h.2 a ha b hb l hl)⟩

variable [IsCNL A]

variable (A) in
theorem red_ext {x y : N} (h : ∀ n, red A n x = red A n y) : x = y :=
  sub_eq_zero.1 (IsCont.krull (A := A) Module.Finite.fg_top fun n => (Submodule.Quotient.eq _).1 (h n))

theorem Sol.lim {x : F.G → N} (h : ∀ n, Sol (qt π n) H (fun a b => s • red A n (c a b)) fun g => red A n (x g)) : Bd π (s • c) (H.subgroupOf F.G) x :=
  ⟨cont_iff.2 fun n => Pres.lc_of_smoothOn (h n).1 _ continuous_subtype_val fun g => g.2, fun a ha b hb => red_ext A fun n => (h n).2 a b ha hb⟩

theorem precomplete (I : Ideal A) [IsPrecomplete I A] : IsPrecomplete I N := by
  refine AdicCompletion.of_surjective_iff.1 ((AdicCompletion.ofTensorProduct_surjective_of_finite I N).forall.2 fun x => ?_)
  change _ ∈ LinearMap.range (AdicCompletion.of I N)
  induction x with
  | zero => rw [map_zero]; exact zero_mem _
  | add _ _ a b => rw [map_add]; exact add_mem a b
  | tmul a x =>
    obtain ⟨a, rfl⟩ := AdicCompletion.of_surjective I A a
    exact ⟨a • x, by rw [AdicCompletion.ofTensorProduct_tmul, map_smul]; exact (algebraMap_smul (AdicCompletion I A) a _).symm⟩

theorem exists_lim {P : ∀ n, (T → JacobsonPowQuotient A N n) → Prop} (ne : ∀ n, ∃ x, P n x) (fin : ∀ n, ∃ Z : Set _, Finite Z ∧ ∀ x y, P n x → P n y → x - y ∈ Z)
    (tr : ∀ m n (φ : JacobsonPowQuotient A N m →ₗ[A] JacobsonPowQuotient A N n), (∀ x, φ (red A m x) = red A n x) → ∀ x, P m x → P n fun t => φ (x t)) :
    ∃ x : T → N, ∀ n, P n fun t => red A n (x t) := by
  choose x hx using fun n => (red_surj (A := A) (N := N) (n := n)).comp_left.exists.1 (ne n)
  have mono {n m} (h : n ≤ m) := Submodule.pow_smul_top_le (Ring.jacobson A) N h
  have this (n) : ∃ y, P n y ∧ ∀ᶠ m in hyperfilter ℕ, red A n ∘ x m = y := by
    obtain ⟨Z, _, h⟩ := fin n
    exact (Ultrafilter.eventually_exists_mem_iff (is := {y | P n y}) ((Z.toFinite.preimage sub_left_injective.injOn).subset fun y k => h y _ k (hx n))).1
      (((eventually_ge_atTop n).filter_mono Nat.hyperfilter_le_atTop).mono fun m le => ⟨_, tr m n (Submodule.factor (mono le)) (fun _ => rfl) _ (hx m), rfl⟩)
  choose y hy ev using fun n => (red_surj (A := A) (N := N) (n := n)).comp_left.exists.1 (this n)
  have : IsPrecomplete (Ring.jacobson A) N := ringJacobson_eq_maximalIdeal A ▸ precomplete _
  choose z hz using fun t => this.prec (f := (y · t)) fun {n m} le =>
    let ⟨_, a, b⟩ := ((ev n).and (ev m)).exists; (congrFun a t).symm.trans (congrArg (Submodule.factor (mono le)) (congrFun b t))
  exact ⟨z, fun n => (congrArg (P n) (funext (hz · n))).mp (hy n)⟩

variable [ResFin p A]

variable (S π) in
structure IsMod : Prop where
  cont : ∀ x, IsCont A (π · x)
  char : (p : A) = 0
  unr : ∀ g ∈ inertiaOff F.G S.set, ∀ x, π g x = x

theorem IsMod.good (h : IsMod S π) (n) : SelmerObstruction.Good 1 S.set (qt π n) := by
  have := ResFin.finite p A
  have := Ideal.finite_quotient_pow (IsNoetherian.noetherian (Ring.jacobson A)) n
  refine ⟨Submodule.finite_quotient_smul _ Module.Finite.fg_top, red_surj.forall.2 fun x => ?_,
    fun m => by rw [pow_one, ← Nat.cast_smul_eq_nsmul A, h.char, zero_smul], fun w hw g hg => red_surj.forall.2 fun x => by rw [← red_act, h.unr g ⟨w, hw, hg⟩]⟩
  exact (smooth₁ (H := ⊤) (n := n) (u := (π · x)) isClosed_univ ((h.cont x).comp continuous_subtype_val)).imp fun U h g m => by
    simpa [red_act] using h 1 g trivial trivial m

theorem IsMod.exists_local (h : IsMod S π) {v : F.Prime} (hc : Cyc π c (Dec v))
    (hs : ∀ U : Submodule A N, (∀ g ∈ Dec v, ∀ x, π g x - x ∈ U) → ∀ x, s • x ∈ U) : ∃ u, Bd π (s • c) (Dec v) u := by
  refine (exists_lim (P := fun n x => Sol (qt π n) v.place.D (fun a b => s • red A n (c a b)) x ∧ ∀ g ∉ Dec v, x g = 0) (fun n => ?_) (fun n => ?_)
    fun m n φ e x k => ⟨k.1.map e, fun g hg => by simp only [k.2 g hg, map_zero]⟩).imp fun x k => Sol.lim fun n => (k n).1
  · have g := h.good n
    have z := Cyc.mem v.place.isClosed_D hc n
    obtain ⟨m, e⟩ := ((Submodule.mkQ_surjective _).comp red_surj) (trace (qt π n) v.place fun a b => red A n (c a b))
    obtain ⟨u, su, hu⟩ := (trace_eq_zero_iff g.smooth ⟨1, g.tors⟩ (Submodule.smul_mem _ s z)).1
      ((trace_map (ρ' := qt π n) ⟨1, g.tors⟩ ⟨1, g.tors⟩ (DistribSMul.toAddMonoidHom _ s) (fun g _ m => ((qt π n g).map_smul s m).symm) z e.symm).trans
      ((Submodule.Quotient.mk_eq_zero _).2 (hs ((coinvRel (qt π n) v.place).comap (red A n))
        (fun a ha x => Submodule.subset_span ⟨a, red A n x, ha, by rw [pmul_eps g.tors]; rfl⟩) m)))
    exact ⟨fun g => if ↑g ∈ v.place.D then u g else 0, ⟨su.imp fun U h a b ha hb m => by simp [ha, mul_mem ha hb, h a b ha hb m],
      fun a b ha hb => by simpa [ha, hb, mul_mem ha hb] using hu a b ha hb⟩, fun g hg => if_neg hg⟩
  · obtain ⟨π', d⟩ := exists_dual (h.good n).isFin (h.good n).tors
    have := d.left.finite; have := d.right.finite
    exact ⟨{h | h ∈ Z1 (qt π n) v.place.D ∧ ∀ g ∉ Dec v, h g = 0}, Nat.finite_of_card_ne_zero ((card_Z1_local_euler_characteristic d v.place).trans_ne
      (mul_pos (pow_pos Nat.card_pos _) Nat.card_pos).ne'), fun x y a b => ⟨a.1.sub b.1, fun g hg => by simp [a.2 g hg, b.2 g hg]⟩⟩

theorem IsMod.exists_global (h : IsMod S π) (hc : Cyc π c ⊤) (lev : ∀ i ∈ inertiaOff F.G S.set, ∀ g h, c (g * i) h = c g h ∧ c g (h * i) = c g h)
    {t : F.Prime → F.G → N} (ht : ∀ v ∈ S.primes, Bd π c (Dec v) (t v)) (le : J ⊆ S.primes) {N₀ : Submodule A N} (kill : Kills S π J s N₀)
    (aug : ∀ g x, π g x - x ∈ N₀) (mc : ∀ g h, c g h ∈ N₀) (mt : ∀ v ∈ J, ∀ g ∈ Dec v, t v g ∈ N₀) :
    ∃ x, Bd π (s • c) ⊤ x ∧ (∀ i ∈ inertiaOff F.G S.set, ∀ g, x (g * i) = x g) ∧ ∀ v ∈ J, ∃ m, ∀ g ∈ Dec v, s • t v g - x g = π g m - m := by
  have ne (n) := finite_global (s := s) (h.good n) (Cyc.mem (H := ⊤) isClosed_univ hc n) (fun w hw a b i _ _ hi => by simp only [lev i ⟨w, hw, hi⟩, and_self])
    (t := fun v g => red A n (t v g)) (fun v hv => ⟨smooth₁ v.place.isClosed_D (ht v hv).1, fun a b ha hb => congrArg (red A n) ((ht v hv).2 a ha b hb)⟩) le
    (N₀ := N₀.map (red A n)) (fun g => red_surj.forall.2 fun x => ⟨_, aug g x, rfl⟩) (fun a b => ⟨_, mc a b, rfl⟩) (fun v hv g hg => ⟨_, mt v hv g hg, rfl⟩) kill.qt
  obtain ⟨x, hx⟩ := exists_lim ne (fun n => ⟨Z1S (qt π n) S.set, finite_Z1S (h.good n).isFin S.isLevel.1, fun x y a b => ⟨a.1.sub b.1, fun w hw g hg => by
      simpa only [Pi.sub_apply, ← a.2.1 g ⟨w, hw, hg⟩ 1, ← b.2.1 g ⟨w, hw, hg⟩ 1, one_mul] using Z1.map_one (a.1.sub b.1)⟩⟩)
    fun m n φ e x k => ⟨k.1.map e, fun i hi g => congrArg φ (k.2.1 i hi g), fun v hv => (k.2.2 v hv).elim fun m k =>
      ⟨φ m, fun g hg => by simpa only [map_sub, map_smul, e, jacobsonPowQuotient_map_equivariant e] using congrArg φ (k g hg)⟩⟩
  refine ⟨x, Sol.lim fun n => (hx n).1, fun i hi g => red_ext A fun n => (hx n).2.1 i hi g, fun v hv => ?_⟩
  obtain ⟨m, hm⟩ := exists_lim (P := fun n (m : Unit → JacobsonPowQuotient A N n) => ∀ g ∈ Dec v, s • red A n (t v g) - red A n (x g) = qt π n g (m ()) - m ())
    (fun n => ((hx n).2.2 v hv).elim fun m k => ⟨fun _ => m, k⟩) (fun n => have := (h.good n).finite; ⟨.univ, inferInstance, fun _ _ _ _ => trivial⟩)
    fun m n φ e x k g hg => by simpa only [map_sub, map_smul, e, jacobsonPowQuotient_map_equivariant e] using congrArg φ (k g hg)
  exact ⟨m (), fun g hg => red_ext A fun n => hm n g hg⟩

end ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality
