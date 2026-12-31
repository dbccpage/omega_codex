import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.LocallyAlgebraicInduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EveryField.Operators.EulerCycles.HidaTheory.CongruenceGroupHomology
noncomputable section
open scoped Classical Pointwise
open Filter Topology Function IsLocalRing
namespace ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
open Ch ArtinAllFields.Cx ArtinAllFields.Cx.Lc ArtinAllFields.Cx.BorelIwasawa
variable {p N : ℕ} [Fact p.Prime] {K O C M M' M'' : Type} [Field K] [NumberField K] [CommRing O] [Field C] [AddCommGroup M] [Module O M] [AddCommGroup M'] [Module O M']
  [AddCommGroup M''] [Module O M''] {T : Set (Pl K)} (X : Side p K) {a : GA K N}
  (D : Dat p N O C T) {J J' J'' : Subgroup (GA K N)} {L : Set (GA K N)} {τ : standardFlagStabilizer p N T} {f : GA K N → O}

def Dat.ci (J : Subgroup (GA K N)) : Submodule O (GA K N → O) where
  carrier := {f | (∀ a (b : standardFlagStabilizer p N T), b.1 ∈ J → f (a * b) = D.χ b * f a) ∧ HasCompactSupport f ∧ ∀ x, f ∈ D.al (𝓟 {a | x⁻¹ * a ∈ J})}
  zero_mem' := ⟨by simp, .zero, fun _ => zero_mem _⟩
  add_mem' x y := ⟨fun a b m => by simp [x.1 a b m, y.1 a b m, mul_add], x.2.1.add y.2.1, fun a => add_mem (x.2.2 a) (y.2.2 a)⟩
  smul_mem' r _ x := ⟨fun a b m => by simp [x.1 a b m, mul_left_comm], x.2.1.comp_left (smul_zero r), fun a => Submodule.smul_mem _ r (x.2.2 a)⟩

theorem Dat.cut (m : f ∈ D.ci J) (y) : {a | y⁻¹ * a ∈ J}.indicator f ∈ D.ci J := by
  refine ⟨fun a b k => by simp [Set.indicator, m.1 a b k, ← mul_assoc, J.mul_mem_cancel_right k], m.2.1.mono (by simp), fun x => ?_⟩
  obtain ⟨α, h, e⟩ := Submodule.smul_mem _ (if y⁻¹ * x ∈ J then (1 : O) else 0) (m.2.2 x)
  refine ⟨α, h, fun a k => Eq.trans (congrArg _ ?_) (e k)⟩
  have : y⁻¹ * a ∈ J ↔ y⁻¹ * x ∈ J := by simpa [mul_assoc] using J.mul_mem_cancel_right (y := y⁻¹ * x) k
  split_ifs with o <;> simp [this, o]

theorem Dat.ci_le (op : IsOpen (J : Set (GA K N))) {S : Submodule O (GA K N → O)} (h : ∀ f ∈ D.ci J, ∀ y, (∀ a, f a ≠ 0 → y⁻¹ * a ∈ J) → f ∈ S) : D.ci J ≤ S := fun f m => by
  have := QuotientGroup.discreteTopology op
  have fin := (m.2.1.image (QuotientGroup.continuous_mk (N := J))).finite_of_discrete
  convert S.sum_mem (t := fin.toFinset) fun y _ => h _ (D.cut m y.out) y.out fun _ => Set.mem_of_indicator_ne_zero (s := {a | y.out⁻¹ * a ∈ J})
  ext a
  simp only [Finset.sum_apply, Set.indicator_apply, Set.mem_setOf, ← QuotientGroup.eq, QuotientGroup.out_eq', Finset.sum_ite_eq', fin.mem_toFinset]
  exact (ite_eq_left_iff.2 fun n => (image_eq_zero_of_notMem_tsupport fun k => n ⟨a, k, rfl⟩).symm).symm

theorem Dat.left_ci : Left (D.ci J) := fun f m g => ⟨fun a b k => by simp only [← mul_assoc, m.1 _ b k], m.2.1.comp_homeomorph (.mulLeft g), fun x =>
  let ⟨α, h, e⟩ := m.2.2 (g * x); ⟨_, D.left α h g, fun a k => @e (g * a) (by simpa [mul_assoc] using k)⟩⟩

variable (p T J) in
abbrev Cos : Type := standardFlagStabilizer p N T ⧸ J.subgroupOf (standardFlagStabilizer p N T)

variable (J) in
def pm : Representation O (standardFlagStabilizer p N T) (Cos p T J →₀ O) := ⟨⟨fun g => Finsupp.lmapDomain O O (g • ·), by ext; simp⟩, fun _ _ => by ext; simp [mul_smul]⟩

theorem permute_single (b c : standardFlagStabilizer p N T) (r : O) : pm J b (.single ↑c r) = .single ↑(b * c) r := Finsupp.mapDomain_single

theorem permute_inv_apply (b c : standardFlagStabilizer p N T) (x : Cos p T J →₀ O) : pm J b⁻¹ x ↑c = x ↑(b * c) := by
  have := Finsupp.mapDomain_apply_of_injective (MulAction.injective b⁻¹) x (b • (c : Cos p T J))
  rwa [inv_smul_smul] at this

abbrev ev1 : (Cos p T J →₀ O) →ₗ[O] O := Finsupp.lapply ↑(1 : standardFlagStabilizer p N T)

variable {F : GA K N → Cos p T J →₀ O}

theorem Dat.val (m : F ∈ D.I (pm J)) (a) (b : standardFlagStabilizer p N T) : ev1 (F (a * b)) = D.χ b * F a b := by simp [m.1, permute_inv_apply]

theorem Dat.ev_inj (m : F ∈ D.I (pm J)) {G} (m' : G ∈ D.I (pm J)) (e : ev1 ∘ F = ev1 ∘ G) : F = G := funext fun a => Finsupp.ext <|
  QuotientGroup.mk_surjective.forall.2 fun b => (D.χ b).mul_right_inj.1 (by rw [← D.val m, ← D.val m']; exact congrFun e _)

theorem Dat.ev_cpt (le : J ≤ cong p K N) (m : F ∈ D.I (pm J)) : HasCompactSupport (ev1 ∘ F) := by
  obtain ⟨Y, c, k⟩ := m.2.2
  choose s hs using fun a => (m.2.1 a).supp
  obtain ⟨t, -, sub⟩ := c.elim_nhds_subcover _ fun a _ => hs a
  refine .of_support_subset_isCompact ((c.mul ((t.biUnion s).finite_toSet.image fun i => i.out.1).isCompact).mul (isCompact_cong (p := p))) fun a n => ?_
  obtain ⟨b, mb⟩ := k a fun z => n (by simp [z])
  obtain ⟨x, mx, z⟩ := Set.mem_iUnion₂.1 (sub mb)
  obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf _) b⁻¹
  refine ⟨_, Set.mul_mem_mul mb ⟨QuotientGroup.mk b⁻¹, Finset.mem_biUnion.2 ⟨x, mx, by_contra fun o => n ?_⟩, rfl⟩, j.1.1⁻¹, inv_mem (le j.2), by simp [e, mul_assoc]⟩
  simpa [z _ o] using D.val m (a * b) b⁻¹

variable (p T J J') in
structure Thin : Prop where
  isOpen : IsOpen (J' : Set (GA K N))
  le : J' ≤ J
  up : ∀ b : standardFlagStabilizer p N T, b.1 ∈ J → b.1 ∈ J'

theorem Dat.stage (t : Thin p T J J') (m : f ∈ D.ci J') {y} (su : ∀ a, f a ≠ 0 → y⁻¹ * a ∈ J') : ∃ F ∈ D.I (pm J), ev1 ∘ F = f ∧
    ∀ a (b : standardFlagStabilizer p N T), y⁻¹ * (a * b) ∈ J' → F a = .single ↑b ((D.χ b)⁻¹.val * f (a * b)) := by
  let G (a : GA K N) (b : standardFlagStabilizer p N T) := ∀ c : standardFlagStabilizer p N T, y⁻¹ * (a * c) ∈ J' → (b : Cos p T J) = c
  have good {a} {b : standardFlagStabilizer p N T} (h : y⁻¹ * (a * b) ∈ J') : G a b := fun c k => QuotientGroup.eq.2 (by
    simpa [mul_assoc, Subgroup.mem_subgroupOf] using t.le (J'.mul_mem (inv_mem h) k))
  choose β hβ using fun a => show ∃ b, G a b from (em (∃ b : standardFlagStabilizer p N T, y⁻¹ * (a * b) ∈ J')).elim (·.imp fun _ => good) fun n => ⟨1, fun c k => (n ⟨c, k⟩).elim⟩
  have key {a b} (h : G a b) (c : standardFlagStabilizer p N T) : Finsupp.single (b : Cos p T J) ((D.χ b)⁻¹.val * f (a * b)) c = (D.χ c)⁻¹.val * f (a * c) := by
    rw [Finsupp.single_apply]; split_ifs with e
    · obtain ⟨j, rfl⟩ := mul_left_surjective b c
      rw [Subgroup.coe_mul, ← mul_assoc a, m.1 _ j (t.up j (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 e)), map_mul, mul_inv, Units.val_mul, mul_assoc, Units.inv_mul_cancel_left]
    · rw [not_not.1 fun n => e (h c (su _ n)), mul_zero]
  obtain ⟨F, hF⟩ : ∃ F : GA K N → Cos p T J →₀ O, ∀ a (c : standardFlagStabilizer p N T), F a c = (D.χ c)⁻¹.val * f (a * c) := ⟨_, fun a => key (hβ a)⟩
  have eq {a b} (h : G a b) : F a = .single ↑b ((D.χ b)⁻¹.val * f (a * b)) := Finsupp.ext (QuotientGroup.mk_surjective.forall.2 fun c => by rw [hF, key h])
  have nb {u : GA K N → GA K N} {a} (c : Continuous u) (e : u a = 1) : ∀ᶠ x in 𝓝 a, u x ∈ J' := c.tendsto' a 1 e (t.isOpen.mem_nhds J'.one_mem)
  refine ⟨F, ⟨fun a b => Finsupp.ext (QuotientGroup.mk_surjective.forall.2 fun c => ?_), fun a => ?_, _, m.2.1, fun a n =>
    ⟨β a, subset_tsupport _ fun z => n (by simp [eq (hβ a), z])⟩⟩, by ext; simp [hF], fun a b h => eq (good h)⟩
  · simp [permute_inv_apply, hF, mul_assoc, -mul_inv_rev, mul_inv]
  obtain ⟨α, h, e⟩ := m.2.2 (a * β a)
  refine (LA.base (f := (D.χ (β a))⁻¹.val • fun x => f (x * β a)) (Finsupp.single (β a : Cos p T J) (1 : O))
    (Submodule.smul_mem _ _ ⟨_, D.𝔄.smul_mem (D.ψ (β a)) h, ?_⟩)).congr ?_
  · exact (nb (u := fun x => (a * β a)⁻¹ * (x * β a)) ((continuous_mul_const _).const_mul _) (inv_mul_cancel _)).mono fun x k => Eq.trans (e k) (D.eig α h ..)
  · filter_upwards [nb (u := fun x => y⁻¹ * a * x⁻¹ * y) (a := a) ((continuous_inv.const_mul _).mul_const _) (by simp)] with x k
    rw [eq (a := x) (b := β a) fun c o => hβ a c (by simpa [mul_assoc] using J'.mul_mem k o), Finsupp.smul_single_one]; rfl

theorem split {G : Type} [Group G] {J B : Subgroup G} {L : Set G} {j} (m : j ∈ J) : (∃ l ∈ L, l ∈ J ∧ l⁻¹ * j ∈ B) → ∃ l ∈ L, ∃ b : B, b.1 ∈ J ∧ j = l * b :=
  fun ⟨l, x, y, z⟩ => ⟨l, x, ⟨_, z⟩, mul_mem (inv_mem y) m, by simp⟩

theorem exists_conj {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {J : Subgroup G} (o : IsOpen (J : Set G)) (g : G) :
    ∃ J' : Subgroup G, IsOpen (J' : Set G) ∧ ∀ a, a ∈ J' ↔ a ∈ J ∧ g * a * g⁻¹ ∈ J :=
  ⟨J ⊓ J.comap (MulAut.conj g).toMonoidHom, o.inter (o.preimage (IsTopologicalGroup.continuous_conj _)), fun _ => .rfl⟩

variable (c : Contr J L τ) (near : ∀ b : standardFlagStabilizer p N T, b.1 ∈ J → D.ψ b = D.e (D.χ b))

def Contr.U : Module.End O (Cos p T J →₀ O) := Finsupp.lmapDomain O O <| Quotient.map' (· * τ⁻¹) fun a b h => QuotientGroup.leftRel_apply.2 (by
  simpa [mul_assoc, Subgroup.mem_subgroupOf] using c.up 1 (a⁻¹ * b) (Subgroup.mem_subgroupOf.1 (QuotientGroup.leftRel_apply.1 h)))

theorem Contr.U_single (b : standardFlagStabilizer p N T) (r : O) : c.U (.single ↑b r) = .single ↑(b * τ⁻¹) r := Finsupp.mapDomain_single

@[elab_as_elim] theorem cos_ind {P : (Cos p T J →₀ O) → Prop} (s : ∀ (b : standardFlagStabilizer p N T) r, P (.single ↑b r)) (add : ∀ x y, P x → P y → P (x + y)) (x) : P x :=
  Finsupp.induction_linear x (by simpa using s 1 0) add (QuotientGroup.mk_surjective.forall.2 s)

theorem Contr.heckeU_permute (b) (x : Cos p T J →₀ O) : c.U (pm J b x) = pm J b (c.U x) :=
  cos_ind (fun _ _ => by simp only [permute_single, c.U_single, mul_assoc]) (by simp +contextual) x

theorem Contr.U_inj : Injective ⇑(1 - c.U (O := O)) := (injective_iff_map_eq_zero _).2 fun x e => by_contra fun n => by
  obtain ⟨h, lt, one⟩ := c.height
  have o (b : standardFlagStabilizer p N T) : h (b : Cos p T J).out = h b := by
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf _) b
    rw [e, map_mul, one j j.2, mul_one]
  obtain ⟨i, m, k⟩ := x.support.exists_min_image (h ·.out) (Finsupp.support_nonempty_iff.2 n)
  rw [show x = c.U x from sub_eq_zero.1 e] at m
  obtain ⟨b, mb, rfl⟩ := QuotientGroup.mk_surjective.exists.1 (Finset.mem_image.1 (Finsupp.mapDomain_support m))
  refine ((o (b * τ⁻¹)).ge.trans (k _ mb)).not_gt (.trans_eq' (mul_lt_of_lt_one_right (zero_lt_iff.2 ((Group.isUnit _).map h).ne_zero) lt) ?_)
  rw [o, ← map_mul, inv_mul_cancel_right]

include c near

theorem Dat.mem_ci (t : Thin p T J J') (m : F ∈ D.I (pm J))
    (h : ∀ a, ev1 (F a) ≠ 0 → ∃ j ∈ J', ∃ α ∈ D.𝔄, ∀ l ∈ L, l ∈ J' → D.e (ev1 (F (a * j * l))) = α (a * j * l)) : ev1 ∘ F ∈ D.ci J' := by
  have q (a) (b : standardFlagStabilizer p N T) (k : b.1 ∈ J) : ev1 (F (a * b)) = D.χ b * ev1 (F a) := by
    rw [D.val m, ← (QuotientGroup.eq (a := 1) (b := b)).2 (by simpa)]; rfl
  refine ⟨fun a b k => q a b (t.le k), D.ev_cpt c.le m, fun x => ?_⟩
  by_cases! z : ∀ a, x⁻¹ * a ∈ J' → ev1 (F a) = 0
  · exact ⟨0, zero_mem _, fun a k => (congrArg D.e (z a k)).trans (map_zero _)⟩
  obtain ⟨a, ma, n⟩ := z
  obtain ⟨j, mj, α, mα, e⟩ := h a n
  suffices ∀ y, x⁻¹ * y ∈ J' → D.e (ev1 (F y)) = α y from ⟨α, mα, this⟩
  intro y k
  obtain ⟨y, rfl⟩ : ∃ z, a * j * z = y := mul_left_surjective (a * j) y
  have k : y ∈ J' := (J'.mul_mem_cancel_left (mul_mem ma mj)).1 (by simpa only [mul_assoc] using k)
  obtain ⟨l, lo, b, mb, rfl⟩ := split (t.le k) (c.dec y (t.le k))
  rw [← mul_assoc, q _ b mb, D.e.map_mul, e l lo ((J'.mul_mem_cancel_right (t.up b mb)).1 k), ← near _ mb, D.eig α mα _ b]

theorem Dat.improve (t : Thin p T J J') (t' : Thin p T J J'') (dn : ∀ l ∈ L, l ∈ J' → τ.1⁻¹ * l * τ ∈ J'') :
    D.ci J'' ≤ (D.I (pm J) ⊓ (D.ci J').comap ((ev1 ∘ₗ c.U).compLeft _)).map (ev1.compLeft _) := D.ci_le t'.isOpen fun f m y su => by
  obtain ⟨F, mF, e, k⟩ := D.stage t' m su
  refine ⟨F, ⟨mF, D.mem_ci c near t ((D.mp c.heckeU_permute).mem F mF) fun a n => ?_⟩, e⟩
  obtain ⟨b, z⟩ := QuotientGroup.mk_surjective.exists.1 (DFunLike.ne_iff.1 (show F a ≠ 0 from fun z => n (by simp [z])))
  have mb := su (a * b) (by rw [← e, comp_apply, D.val mF]; simpa using z)
  rw [comp_apply, k a b mb, c.U_single] at n
  obtain ⟨α, h, e⟩ := m.2.2 y
  refine ⟨_, t.up (b * τ⁻¹) (by simpa [Subgroup.mem_subgroupOf] using QuotientGroup.eq.1 (Finsupp.single_apply_ne_zero.1 n).1), _, D.𝔄.smul_mem (D.e (D.χ τ)⁻¹.val * D.ψ τ) h, fun l lo ml => ?_⟩
  have o : y⁻¹ * (a * ↑(b * τ⁻¹) * l * τ) ∈ J'' := by simpa [mul_assoc] using J''.mul_mem mb (dn l lo ml)
  rw [comp_apply, k _ τ o, c.U_single, mul_inv_cancel, Finsupp.lapply_apply, Finsupp.single_eq_same, D.e.map_mul, eventually_principal.1 e _ o, D.eig α h, ← mul_assoc]; rfl

variable [IsDomain O] [IsDiscreteValuationRing O] [NeZero N]

theorem Dat.control [Module.Projective O M] {ρ : Representation O (standardFlagStabilizer p N T) M} (sm' : ∀ x, IsLocallyConstant (ρ · x)) {q : (Cos p T J →₀ O) →ₗ[O] M}
    (hq : ∀ b x, q (pm J b x) = ρ b (q x)) (ex : Exact ⇑(1 - c.U (O := O)) q) (su : Surjective q) (n) : HasFiniteHomology O (X.sys (D.I ρ) ∅).Ch n := by
  choose Jr op mem using fun r : ℕ => exists_conj c.isOpen (τ.1 ^ r)
  have sb (F : GA K N → Cos p T J →₀ O) : ⇑(1 - c.U (O := O)) ∘ F = F - c.U ∘ F := funext fun _ => by simp
  have t (r) : Thin p T J (Jr r) := ⟨op r, fun _ m => ((mem ..).1 m).1, fun b m => (mem ..).2 ⟨m, c.up r b m⟩⟩
  have j0 : Jr 0 = J := by ext; simp [mem]
  let S (r) := D.I (pm J) ⊓ (D.ci (Jr r)).comap (ev1.compLeft _)
  have mono (r) : D.ci (Jr 0) ≤ D.ci (Jr r) := j0.symm ▸ fun f m => ⟨fun a b k => m.1 a b ((t r).le k), m.2.1, fun x => (m.2.2 x).imp fun _ h => ⟨h.1, fun _ k => h.2 ((t r).le k)⟩⟩
  have imp (r) := D.improve c near (t r) (t (r + 1)) fun l lo m => (mem ..).2 ⟨c.down l lo ((t r).le m), by
    simpa [pow_succ, mul_assoc] using ((mem ..).1 m).2⟩
  have step {r F} (m : F ∈ S (r + 1)) : c.U ∘ F ∈ S r := by
    obtain ⟨G, k, e⟩ := imp r m.2
    obtain rfl := D.ev_inj k.1 m.1 e
    exact ⟨(D.mp c.heckeU_permute).mem _ m.1, k.2⟩
  have all {F} (m : F ∈ D.I (pm J)) : ∃ r, F ∈ S r := by
    obtain ⟨V, nV, k⟩ := LA.radius (fun a => (m.2.1 a).al ev1) (D.ev_cpt c.le m) continuous_mul
    exact (c.small V nV).imp fun r h => ⟨m, D.mem_ci c near (t r) m fun a n => ⟨1, one_mem _, (k (a * 1) (by rw [mul_one]; exact subset_tsupport _ n)).imp fun _ e =>
      ⟨e.1, fun l lo m => e.2 l (h l lo ((mem ..).1 m).2)⟩⟩⟩
  have fin (n) : HasFiniteHomology O (X.sys (S 0) ∅).Ch n ∧ Left (S 0) := by
    have l : Left (S 0) := fun F m g => ⟨D.left_I F m.1 g, D.left_ci _ m.2 g⟩
    refine ⟨IsCoefficientMap.fin_of_bij X (w := ev1) ⟨l, D.left_ci (J := Jr 0), fun _ m => m.2⟩ (fun F m e => D.ev_inj m.1 (zero_mem _) e) (fun f m => ?_)
      (finite_arith X (t 0).isOpen (j0.le.trans c.le) D.left_ci (fun f m => by simpa using D.cut m 1) (fun _ m => m.2.1)
        (fg_comap D.inj (D.fg.map (LinearMap.funLeft C C Subtype.val)) ?_) n), l⟩
    · obtain ⟨G, k, rfl⟩ := imp 0 (mono 1 m); exact ⟨G, ⟨k.1, m⟩, rfl⟩
    · rintro _ ⟨f, m, rfl⟩
      exact (m.2.2 1).imp fun α h => ⟨h.1, funext fun j => Eq.symm (@h.2 j (by simp))⟩
  have sm (x : Cos p T J →₀ O) : IsLocallyConstant (pm J · x) := by
    have := QuotientGroup.discreteTopology (N := J.subgroupOf (standardFlagStabilizer p N T)) (c.isOpen.preimage continuous_subtype_val)
    refine cos_ind (fun b r => ?_) (fun _ _ x y => by simp only [map_add]; exact x.add y) x
    simp only [permute_single]
    exact (IsLocallyConstant.of_discrete fun i : Cos p T J => Finsupp.single i r).comp_continuous (QuotientGroup.continuous_mk.comp (continuous_mul_const b))
  have sp := spl_of c.U_inj ex su
  refine IsCoefficientMap.fin_coker X (w := 1 - c.U) ⟨(fin 0).2, (fin 0).2, fun F m => by rw [sb]; exact (S 0).sub_mem m (step ⟨m.1, mono 1 m.2⟩)⟩ ⟨(fin 0).2, D.left_I, fun F m => (D.mp hq).mem F m.1⟩
    c.U_inj ex.apply_apply_eq_zero (fun G m z => ?_) (fun G m => ?_) (fin _).1 (fin _).1
  · obtain ⟨F, k, e⟩ := D.lift sm sm (fun _ _ => by simp [c.heckeU_permute]) sp.1 m.1 fun a => (ex _).1 (congrFun z a)
    obtain ⟨r, k⟩ := all k
    induction r with
    | zero => exact ⟨F, k, e⟩
    | succ r ih => rw [← e, sb] at m; exact ih (((S r).sub_mem_iff_left (step k)).1 ⟨m.1, mono r m.2⟩)
  · obtain ⟨F, o, e⟩ := D.lift sm sm' hq sp.2 m fun a => su _
    obtain ⟨r, k⟩ := all o
    induction r generalizing F with
    | zero => exact ⟨F, k, e⟩
    | succ r ih => exact ih _ (step k).1 (.trans (funext fun a => (sub_eq_zero.1 (by simpa using ex.apply_apply_eq_zero (F a))).symm) e) (step k)

omit c near

theorem exists_coker (w : M →ₗ[O] M') : ∃ (Q : Type) (_ : AddCommGroup Q) (_ : Module O Q) (π : M' →ₗ[O] Q), Exact w π := ⟨_, _, _, _, w.exact_map_mkQ_range⟩

theorem Dat.finite (lev : IsLev p T) (n) : HasFiniteHomology O (X.sys D.ps ∅).Ch n := by
  obtain ⟨V, nV, near⟩ := D.near
  obtain ⟨J, L, τ, c, sub⟩ := exists_contr lev nV
  obtain ⟨Λ, _, fg, κ, su, ker⟩ := c.exists_quot lev.finite
  have := Group.fg_iff_monoid_fg.1 fg
  have := Algebra.FiniteType.isNoetherianRing O (MonoidAlgebra O Λ)
  have := QuotientGroup.discreteTopology (N := J.subgroupOf (standardFlagStabilizer p N T)) (c.isOpen.preimage continuous_subtype_val)
  have one (b) (m : b = τ ∨ b.1 ∈ J) : κ b = 1 := ker.ge (Subgroup.subset_closure m)
  have o (b : standardFlagStabilizer p N T) : κ (b : Cos p T J).out = κ b := by
    obtain ⟨j, e⟩ := QuotientGroup.mk_out_eq_mul (J.subgroupOf _) b
    rw [e, map_mul, one j (.inr j.2), mul_one]
  let k := (MonoidAlgebra.of O Λ).comp κ
  have lc : IsLocallyConstant k := by
    convert (IsLocallyConstant.of_discrete fun i : Cos p T J => k i.out).comp_continuous QuotientGroup.continuous_mk
    exact funext (by simp only [k, comp_apply, MonoidHom.comp_apply, o, implies_true])
  obtain ⟨q, hq⟩ : ∃ q : (Cos p T J →₀ O) →ₗ[O] MonoidAlgebra O Λ, ∀ (b : standardFlagStabilizer p N T) r, q (.single ↑b r) = r • k b :=
    ⟨Finsupp.linearCombination O (k ·.out), fun b r => by simp [k, o]⟩
  obtain ⟨Q, _, _, π, hπ⟩ := exists_coker (1 - c.U (O := O))
  have inv (h) (m : h ∈ κ.ker) (b r) : π (.single ↑(b * h) r) = π (.single ↑b r) := by
    rw [ker] at m
    induction m using Subgroup.closure_induction generalizing b with
    | mem x m =>
      rcases m with rfl | m
      · exact sub_eq_zero.1 ((π.map_sub ..).symm.trans ((hπ _).2 ⟨.single ↑(b * x) r, by simp [c.U_single]⟩))
      · rw [QuotientGroup.mk_mul_of_mem b (s := J.subgroupOf _) m]
    | one => rw [mul_one]
    | mul x y _ _ u v => rw [← mul_assoc, v, u]
    | inv x _ u => rw [← u, inv_mul_cancel_right]
  have back (x) : (MonoidAlgebra.basis Λ O).constr O (fun l => π (.single ↑(surjInv su l) 1)) (q x) = π x := by
    refine cos_ind (fun b r => ?_) (fun _ _ x y => by simp only [map_add, x, y]) x
    rw [hq, map_smul, show k b = MonoidAlgebra.basis Λ O (κ b) by simp [k], Module.Basis.constr_basis, ← map_smul, Finsupp.smul_single_one,
      ← inv (b⁻¹ * surjInv su (κ b)) (by simp [surjInv_eq]) b, mul_inv_cancel_left]
  have h := D.control X c (fun b m => near b (sub _ m)) (ρ := via O (MonoidAlgebra O Λ) k) (fun x => lc.comp (· • x)) (q := q)
    (fun b x => cos_ind (fun _ _ => by rw [permute_single, hq, hq, map_smul, map_mul]; rfl) (by simp +contextual) x)
    (fun x => ⟨fun z => (hπ x).1 ((back x).symm.trans (by rw [z, map_zero])), by
      rintro ⟨x, rfl⟩
      exact cos_ind (fun _ _ => by simp [c.U_single, hq, k, one τ (.inl rfl)]) (fun _ _ x y => by simp only [map_add, x, y, add_zero]) x⟩)
    (LinearMap.range_eq_top.1 (top_unique ((MonoidAlgebra.basis Λ O).span_eq.ge.trans (Submodule.span_le.2 (Set.range_subset_iff.2
      (su.forall.2 fun b => ⟨.single ↑b 1, by simp [hq, k]⟩))))))
  let ε := MonoidAlgebra.lift O O Λ 1
  let := ε.toRingHom.toAlgebra
  have : IsScalarTower O (MonoidAlgebra O Λ) O := .of_algebraMap_eq fun x => (ε.commutes x).symm
  have := Module.Finite.of_restrictScalars_finite O (MonoidAlgebra O Λ) O
  have := D.devissage (M := O) X k lc h n
  rwa [show via O O k = 1 from MonoidHom.ext fun b => LinearMap.ext fun x => show ε (k b) * x = x by simp [ε, k]] at this

theorem Dat.exists_one (lev : IsLev p T) : ∃ f ∈ D.ps, f 1 = 1 := by
  obtain ⟨V, nV, near⟩ := D.near
  obtain ⟨J, L, τ, c, sub⟩ := exists_contr lev nV
  obtain ⟨α, h, top⟩ := D.top
  have this (a) : ∃ x, D.e x = if a ∈ J then α a else 0 := by
    split_ifs with m
    · obtain ⟨l, lo, b, mb, rfl⟩ := split m (c.dec a m)
      exact ⟨_, (near b (sub _ mb)).symm.trans (by simpa [top l (c.low l lo)] using (D.eig α h l b).symm)⟩
    · exact ⟨0, map_zero _⟩
  choose f hf using this
  have su (a) (n : f a ≠ 0) : a ∈ J := by_contra fun m => n (D.inj (by simp [hf, m]))
  obtain ⟨F, m, -, e⟩ := D.stage (f := f) ⟨c.isOpen, le_rfl, fun _ => id⟩ ⟨fun a b m => D.inj (by simp [hf, J.mul_mem_cancel_right m, D.eig α h, near b (sub _ m)]),
    .of_support_subset_isCompact (isCompact_cong (p := p)) fun a n => c.le (su a n), fun x => ⟨if x ∈ J then α else 0, by split_ifs; exacts [h, zero_mem _], fun a k => by
      have : a ∈ J ↔ x ∈ J := by simpa using J.mul_mem_cancel_right (y := x) k
      simp [hf, this, ite_apply]⟩⟩ (y := 1) (by simpa using su)
  refine ⟨_, (D.mp (w := Finsupp.linearCombination O fun _ => (1 : O)) fun b x => cos_ind (fun _ _ => by simp [permute_single]) (by simp +contextual) x).mem F m, D.inj ?_⟩
  simp [e 1 1 (by simp), hf, top 1 fun _ _ _ => rfl]

end ArtinAllFields.EF.Op.EulerCycleRatio.HidaTheory
