import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.ArcLemmas.Defs
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.Basic
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Join.PrimitiveIdempotents
import Gln.ArtinConjecture.AllFields.EveryField.ParallelLoci.RegularCompressions.TriangleLines
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
open CategoryTheory IsLocalRing Function
open Ex (OrdinaryComplexParts Unital emap)
open Ex.OrdinaryComplexParts
open ArtinAllFields.OperatorCalculus (tens Htpy)
open ArtinAllFields.OperatorCalculus.OperatorSummand (H H_comp H_id Cls cls_of_d exists_cls cls_d)
open ArtinAllFields.CyclicPatchedModules (boundary₂)
open Finsupp renaming linearCombination → lc
variable {O B : Type} {Ω : Type*} [CommRing O] [CommRing B] {P Q : ArtinAllFields.OperatorCalculus.Cx O} {X Y Z : OrdinaryComplexParts O Ω} {i j : ℤ} {e z : Ω →₀ O} {θ val : Ω → O} {I : Ideal O} {u k w : O}

namespace ArcCohomologyAlgebra

theorem exists_prime [IsLocalRing O] (reg : ∀ x, w * x ∈ I → x ∈ I) (hu : u ∉ I) (hk : k ∉ I) (dep : ∀ x, u * x ∈ I → k * x ∈ I ⊔ .span {w} → x ∈ I ⊔ .span {w}) :
    ∃ q : Ideal O, q.IsPrime ∧ w ∉ q ∧ (∀ x, u * x ∈ I → x ∈ q) ∧ ∀ x, k * x ∈ I → x ∈ q := by
  suffices w ∉ Ideal.radical (Submodule.comap (.mulLeft O u) I ⊔ Submodule.comap (.mulLeft O k) I) by
    simp only [Ideal.radical_eq_sInf, Ideal.mem_sInf, not_forall] at this
    obtain ⟨q, ⟨l, pr⟩, n⟩ := this
    exact ⟨q, pr, n, fun _ m => l (Ideal.mem_sup_left m), fun _ m => l (Ideal.mem_sup_right m)⟩
  suffices ∀ (m : ℕ) a, u * a ∈ I → k * (w ^ m - a) ∉ I from fun ⟨m, h⟩ => by
    obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 h
    exact this m a ha (by rw [← e, add_sub_cancel_left]; exact hb)
  intro m
  induction m with
  | zero => exact fun a ha hb => (isUnit_or_isUnit_one_sub_self a).elim (fun h => hu ((I.mul_unit_mem_iff_mem h).1 ha)) fun h => hk ((I.mul_unit_mem_iff_mem h).1 (by simpa using hb))
  | succ m ih =>
    intro a ha hb
    simp only [sup_comm I, Ideal.mem_span_singleton_sup] at dep
    obtain ⟨c, i, hi, rfl⟩ := dep a ha ⟨k * w ^ m, _, I.neg_mem hb, by ring⟩
    exact ih c (reg _ (by convert I.sub_mem ha (I.mul_mem_left u hi) using 1; ring)) (reg _ (by convert I.add_mem hb (I.mul_mem_left k hi) using 1; ring))

theorem H_htpy {f g : P ⟶ Q} (h : Htpy f g) : H f j = H g j := congrArg ModuleCat.Hom.hom (h.some.homologyMap_eq j)
theorem H_null {f : P ⟶ Q} : HomologicalComplex.homologyMap f j = 0 ↔ ∀ x, H f j x = 0 := ModuleCat.hom_ext_iff.trans LinearMap.ext_iff

theorem H_act (X : OrdinaryComplexParts O Ω) (z x) : H (X.act z) j x = ∑ T ∈ z.support, z T • H (X.op T) j x := by
  let L : (X.X ⟶ X.X) →ₗ[O] X.X.homology j := ⟨⟨fun f => H f j x, fun _ _ => by simp [H]⟩,
    fun c f => congr($(ShortComplex.homologyMap_smul ((HomologicalComplex.shortComplexFunctor _ _ j).map f) c).hom x)⟩
  exact (map_sum L _ _).trans (Finset.sum_congr rfl fun _ _ => L.map_smul _ _)

def IsEquivariantOnHomology (f : X.X ⟶ Y.X) : Prop := ∀ z j x, H (Y.act z) j (H f j x) = H f j (H (X.act z) j x)

theorem eqt {f : X.X ⟶ Y.X} (h : ∀ T, Htpy (X.op T ≫ f) (f ≫ Y.op T)) : IsEquivariantOnHomology f := fun z j x => by
  rw [H_act, H_act]; simp only [map_sum, map_smul, ← H_comp, H_htpy (h _)]

theorem IsEquivariantOnHomology.op {f : X.X ⟶ Y.X} (h : IsEquivariantOnHomology f) (T j x) : H (Y.op T) j (H f j x) = H f j (H (X.op T) j x) := by simpa only [act_single] using h (.single T 1) j x

theorem mid (t : InductionComplexes.Tri X.op Y.op Z.op) : ∃ (f : X.X ⟶ Y.X) (h : Y.X ⟶ Z.X), IsEquivariantOnHomology f ∧ IsEquivariantOnHomology h ∧ ∀ j x, H h j x = 0 → ∃ y, H f j y = x :=
  let ⟨f, h, k, ex⟩ := t
  ⟨f, h, eqt fun T => (k T).1, eqt fun T => (k T).2, fun j x => (ex j).elim fun _ h => (h.2.1 x).1⟩

theorem of_null (t : InductionComplexes.Tri X.op Y.op Z.op) (n : Htpy (Z.act e) 0) : ∃ f : X.X ⟶ Y.X, IsEquivariantOnHomology f ∧ ∀ j x, ∃ y, H f j y = H (Y.act e) j x :=
  let ⟨f, h, a, b, ex⟩ := mid t
  ⟨f, a, fun j x => ex j _ (by rw [← b, H_htpy n]; simp [H])⟩

theorem crossing_eqv {𝔐} (h : Crossing X Z 𝔐 θ j I u k) (q : X.Eqv Y) : Crossing Y Z 𝔐 θ j I u k := by
  obtain ⟨f, a, -⟩ := q
  replace a := eqt a
  have b (i) : Bijective (H f.hom i) := (f.toHomologyIso i).toLinearEquiv.bijective
  obtain ⟨z, c, un, ann, gen, v⟩ := h.top
  exact ⟨fun i ne => (h.off i ne).imp fun z h => ⟨h.1, H_null.2 ((b i).2.forall.2 fun x => by rw [a, H_null.1 h.2, map_zero])⟩,
    ⟨z, H f.hom j c, un, fun r => by rw [← map_smul, map_eq_zero_iff _ (b j).1, ann],
      (b j).2.forall.2 fun x => (gen x).imp fun r e => (a ..).trans ((congrArg _ e).trans (map_smul ..)),
      fun T m => show H _ j (H _ j _) = _ by rw [a.op, a, ← map_smul]; exact congrArg _ (v T m)⟩, h.kills, h.u_ne, h.k_ne, h.depth⟩

theorem mem_boundaries_iff_class_eq_zero {y : P.X j} {c} (h : Cls P y c) : y ∈ boundary₂ P ⊥ j ↔ c = 0 :=
  mem_boundaries_bot_iff₄.trans ⟨fun ⟨b, e⟩ => h.unique (cls_d P j b) e.symm, fun e => Cls.exists_d (e ▸ h) (by omega)⟩

theorem up_surj {f : O →+* B} (su : Surjective f) : Surjective (up f P i) :=
  have : RingHomSurjective f := ⟨su⟩
  up_ind (LinearMap.range (up f P i)) fun x => ⟨x, rfl⟩

theorem up_ker {f : O →+* B} (_ : Module.Free O (P.X i)) {x} (h : up f P i x = 0) : x ∈ RingHom.ker f • (⊤ : Submodule O (P.X i)) := by
  let := f.toAlgebra
  have b := Module.Free.chooseBasis O (P.X i)
  rw [← b.linearCombination_repr x]
  refine Submodule.sum_mem _ fun a _ => Submodule.smul_mem_smul (?_ : algebraMap O B _ = 0) trivial
  simpa [Algebra.smul_def] using congrArg ((b.baseChange B).repr · a) (show (1 : B) ⊗ₜ[O] x = 0 from h)

variable [IsLocalRing O] [IsLocalRing B]

theorem π_ι (m : X.Part e) (x) : H m.π j (H m.ι j x) = x := by rw [← H_comp, H_htpy m.ιπ, H_id]
theorem ι_π (m : X.Part e) (x) : H (X.act e) j x = H m.ι j (H m.π j x) := by rw [← H_comp, H_htpy m.πι]

theorem prim_surj {𝔐} (h : X.Prim 𝔐 θ e) : ∃ m : X.Part e, ∀ z, Unital 𝔐 θ z → ∀ j y, ∃ x, H m.π j (H (X.act z) j x) = y := h.imp fun m h z u j y => by
  have := h z u
  obtain ⟨x, e⟩ := (asIso (HomologicalComplex.homologyMap (m.ι ≫ X.act z ≫ m.π) j)).toLinearEquiv.surjective y
  exact ⟨H m.ι j x, by rw [← H_comp, ← H_comp]; exact e⟩

theorem mem_of_nakayama (m : X.Part e) (N : Submodule O (m.P.X i)) (h : ∀ x, x ∈ N ⊔ maximalIdeal O • ⊤) (x) : x ∈ N :=
  Submodule.le_of_le_smul_of_le_jacobson_bot (m.ff i).1.fg_top (maximalIdeal_le_jacobson _) (fun x _ => h x) trivial

theorem above (m : X.Part e) (b : ℤ) (bd : ∀ i > b, Subsingleton (X.X.X i)) (ex : ∀ i > j, ∀ c : m.P.homology i, c = 0) (i) (l : j < i) (x : m.P.X i) : x = 0 := by
  refine mem_of_nakayama m ⊥ (fun x => Submodule.mem_sup_right ?_) x
  by_cases h : b < i
  · have := congr($(m.ιπ.some.symm.comm i).hom x)
    rw [dNext_eq (i' := i + 1) _ rfl, prevD_eq (j' := i - 1) _ (by simp)] at this
    simp only [HomologicalComplex.comp_f, HomologicalComplex.id_f, ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_add, ModuleCat.hom_comp, LinearMap.add_apply,
      LinearMap.comp_apply, (bd i h).elim ((m.ι.f i).hom x) 0, map_zero, add_zero] at this
    rw [this]
    exact add_mem (Submodule.smul_top_le_comap_smul_top _ _ (m.min _ _ ⟨x, rfl⟩)) (m.min _ _ ⟨_, rfl⟩)
  · obtain ⟨c, k⟩ := cls_of_d (y := x) (above m b bd ex (i + 1) (by omega) _)
    exact m.min (i - 1) i (Cls.exists_d (ex i l c ▸ k) (by omega))
termination_by (b + 1 - i).toNat

theorem pull {f : O →+* B} (su : Surjective f) (m : X.Part e) {Y : OrdinaryComplexParts B Ω} {𝔐 θ z} (pr : Y.Prim 𝔐 θ (emap f e)) (t : InductionComplexes.Tri Y.op (X.bc f).op (Z.bc f).op)
    (n : Htpy (Z.act e) 0) (un : Unital 𝔐 θ z) (r c : O) (y) (h : ∀ x, ∃ a : B, f r • H (Y.act z) i x = a • f c • y) :
    ∃ v : m.P.X i, ∀ x, (m.P.d i (i + 1)).hom x ∈ RingHom.ker f • (⊤ : Submodule O _) →
      ∃ (a : O) (b : _), r • x - a • c • v - (m.P.d (i - 1) i).hom b ∈ RingHom.ker f • (⊤ : Submodule O _) := by
  have := IsLocalHom.of_surjective f su
  obtain ⟨o, ho⟩ := prim_surj pr
  obtain ⟨g, eg, hg⟩ := of_null (e := emap f e) t (by rw [act_baseChange]; simpa using homotopic_tens_map n f)
  obtain ⟨v, k⟩ : ∃ v : (m.bc f).P.homology i, ∀ x, ∃ a : B, f r • x = a • f c • v := ⟨H (m.bc f).π i (H g i (H (Y.act (emap f e)) i y)), fun x => by
    obtain ⟨s, hs⟩ := hg i (H (m.bc f).ι i x)
    obtain ⟨s', hs'⟩ := ho z un i (H o.π i s)
    refine (h s').imp fun a e => ?_
    simp only [← map_smul, ← e]
    simp only [map_smul]
    rw [ι_π o, hs', ← ι_π o, ← eg, hs]; simp only [ι_π (m.bc f), ArcCohomologyAlgebra.π_ι (m.bc f)]⟩
  obtain ⟨v', cv⟩ := (up_surj (P := m.P) su).exists.1 (exists_cls v)
  refine ⟨v', fun x d => ?_⟩
  obtain ⟨s, cs⟩ := cls_of_d (Z := (m.bc f).P) (y := up f m.P i x) (up_small le_rfl d)
  obtain ⟨a, e⟩ := su.exists.1 (k s)
  have := (cs.smul (f r)).sub ((cv.smul (f c)).smul (f a))
  rw [e, sub_self] at this
  obtain ⟨b, hb⟩ := (up_surj (P := m.P) su).exists.1 (this.exists_d (j := i - 1) (by omega))
  exact ⟨a, b, up_ker (m.ff i).2 (by simp only [map_sub, LinearMap.map_smulₛₗ]; exact sub_eq_zero.2 hb.symm)⟩

structure Line (X : OrdinaryComplexParts O Ω) (e) (I : Ideal O) (val : Ω → O) (c : X.X.homology j) : Prop where
  fix : H (X.act e) j c = c
  gen : ∀ x, ∃ r : O, H (X.act e) j x = r • c
  ann : ∀ r : O, r • c = 0 ↔ r ∈ I
  val : ∀ T, H (X.act e) j (H (X.op T) j c) = val T • c

theorem exists_line (m : X.Part e) {v : m.P.X j} (d : (m.P.d j (j + 1)).hom v = 0) (gen : ∀ y ∈ CyclicPatchedModules.cyc m.P ⊥ j, ∃ a : O, y - a • v ∈ boundary₂ m.P ⊥ j)
    (ann : ∀ a : O, a • v ∈ boundary₂ m.P ⊥ j ↔ a ∈ I) (hv : ∀ T, ((m.ι ≫ X.op T ≫ m.π).f j).hom v - val T • v ∈ boundary₂ m.P ⊥ j) : ∃ c : X.X.homology j, Line X e I val c := by
  obtain ⟨c, k⟩ := cls_of_d d
  refine ⟨H m.ι j c, by rw [ι_π m, π_ι], fun x => ?_, fun r => by rw [← map_smul, map_eq_zero_iff _ (LeftInverse.injective (π_ι m)), ← mem_boundaries_iff_class_eq_zero (k.smul r), ann], fun T => ?_⟩
  · obtain ⟨y, l⟩ := exists_cls (H m.π j x)
    exact (gen y (cyc_bot.2 (l.d _))).imp fun a h => by rw [ι_π m, sub_eq_zero.1 ((mem_boundaries_iff_class_eq_zero (l.sub (k.smul a))).1 h), map_smul]
  · rw [ι_π m, ← map_smul, ← sub_eq_zero.1 ((mem_boundaries_iff_class_eq_zero ((k.map _).sub (k.smul _))).1 (hv T)), H_comp, H_comp]

omit [IsLocalRing B] in
theorem exists_vec (m : X.Part e) (bd : ∀ i > j, ∀ x : m.P.X i, x = 0) {v : m.P.X j} {ε : _ →ₗ[O] O} (gen : ∀ x, ε x • v = x) {f : O →+* B}
    (l : ∀ a : O, a • v ∈ boundary₂ m.P ⊥ j → f a = 0) {Y} (h : (X.bc f).Eqv Y) :
    ∃ c : Vec Y.X j, c.IsProj (Y.act (emap f e)) ∧ ∀ T, c.val (Y.op T) = f (ε (((m.ι ≫ X.op T ≫ m.π).f j).hom v)) := by
  obtain ⟨ε', k, z⟩ := exists_form f ε fun z b => l _ (by rwa [gen])
  obtain ⟨ι, π, a, b, c⟩ := h.retract (m.part_homotopic_baseChange f).1 (m.part_homotopic_baseChange f).2
  have top {i} (lt : j < i) (x : ((tens f).cx.obj m.P).X i) : x = 0 := up_ind ⊥ (fun x => by rw [bd i lt x, map_zero]; exact zero_mem _) x
  have o : f (ε v) = 1 := by simpa [sub_eq_zero] using l (ε v - 1) (by simp [sub_smul, gen])
  obtain ⟨w, pr, hw⟩ := vec_retract a b top z ((k v).trans o) (s := 0) (up_ext fun x => by
    rw [LinearMap.comp_zero, LinearMap.sub_apply, LinearMap.smulRight_apply, k, ← LinearMap.map_smulₛₗ, gen]; exact (sub_self _).symm)
  refine ⟨w, pr, fun T => ?_⟩
  have d := hw _ _ (c (.single T 1))
  rw [act_single, act_single] at d
  exact d.trans (k (((m.ι ≫ X.op T ≫ m.π).f j).hom v))

variable [Monoid Ω] {𝔐 : Submonoid Ω}

structure IsCh (𝔐 : Submonoid Ω) (θ : Ω → O) : Prop where
  one : residue O (θ 1) = 1
  mul : ∀ T ∈ 𝔐, ∀ T' ∈ 𝔐, residue O (θ (T * T')) = residue O (θ T) * residue O (θ T')

theorem resolves (ch : IsCh 𝔐 θ) (h : Crossing X Z 𝔐 θ j I u k) (fin : X.IsFin) (un : Unital 𝔐 θ e) (pr : X.Prim 𝔐 θ e) :
    ∃ val, X.Resolves e j I val ∧ ∀ T ∈ 𝔐, residue O (val T) = residue O (θ T) := by
  obtain ⟨m, su⟩ := prim_surj pr
  obtain ⟨z, c, uz, ann, gen, hv⟩ := h.top
  choose r hr using gen
  have key {x a} (e : (HomologicalComplex.homologyMap (X.act z) j).hom x = a • c) : residue O (r x) = residue O a :=
    Ideal.Quotient.eq.2 (le_maximalIdeal (J := I) (fun e => h.k_ne (e ▸ trivial)) ((ann _).1 (by rw [sub_smul, ← hr, e, sub_self])))
  obtain ⟨φ, hφ⟩ : ∃ φ : X.X.homology j →ₗ[O] ResidueField O, ∀ x, φ x = residue O (r x) := ⟨⟨⟨fun x => residue O (r x),
    fun x y => key (a := r x + r y) (by rw [map_add, hr, hr, add_smul])⟩, fun a x => key (a := a * r x) (by rw [map_smul, hr, mul_smul])⟩, fun _ => rfl⟩
  obtain ⟨ρ, hρ⟩ := fin.hom
  let G (x a) := ∀ T ∈ 𝔐, φ (H (X.op T) j x) = residue O (θ T) * a
  have g₀ {x a} (g : G x a) : φ x = a := by simpa [← hρ, H_id, ch.one] using g 1 𝔐.one_mem
  have g₁ {x a} (g : G x a) {U} (m : U ∈ 𝔐) : G (H (X.op U) j x) (residue O (θ U) * a) := fun T k => by
    rw [← mul_assoc, ← ch.mul T k U m, ← g _ (𝔐.mul_mem k m), ← hρ, map_mul]; exact congrArg φ (H_comp _ _ x).symm
  have g₂ {x a} (g : G x a) : G (H (X.act e) j x) (residue O (lc O θ e) * a) := fun T k => by
    simp only [H_act, map_sum, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun U m => by rw [map_smul, map_smul, g₁ g (un.supp U m) T k, Algebra.smul_def, smul_eq_mul, map_mul, ResidueField.algebraMap_eq]; ring
  have gc : G c 1 := fun T m => by rw [hφ, mul_one]; exact key (hv T m)
  have ne := (residue_ne_zero_iff_isUnit _).2 un.unit
  have gen (y) : ∃ a : O, y = a • H m.π j c := by obtain ⟨x, rfl⟩ := su z uz j y; exact ⟨r x, (congrArg _ (hr x)).trans (map_smul ..)⟩
  have off (i) (n : i ≠ j) (y : m.P.homology i) : y = 0 := by
    obtain ⟨z, u, k⟩ := h.off i n
    obtain ⟨x, rfl⟩ := su z u i y
    rw [H_null.1 k, map_zero]
  have ex (i) (n : i ≠ j) : CyclicPatchedModules.cyc m.P ⊥ i ≤ boundary₂ m.P ⊥ i := fun y d => (cls_of_d (cyc_bot.1 d)).elim fun c k => (mem_boundaries_iff_class_eq_zero k).2 (off i n c)
  obtain ⟨v, cv⟩ := exists_cls (H m.π j c)
  obtain ⟨b, bd⟩ := fin.bd
  choose val hval using fun T => gen (H (m.ι ≫ X.op T ≫ m.π) j (H m.π j c))
  refine ⟨val, ⟨m, ⟨m.ff, fun i l => subsingleton_of_forall_eq 0 (above m b bd (fun i l => off i l.ne') i l),
    ⟨fun i l => ex i l.ne', v, cyc_bot.2 (cv.d _), fun y d => ?_, fun a => (mem_boundaries_iff_class_eq_zero (cv.smul a)).trans ⟨fun q => ?_, fun q => ?_⟩⟩, fun i l => ex i l.ne⟩, fun T y d => ?_⟩, fun T t => ?_⟩
  · obtain ⟨s, k⟩ := cls_of_d (cyc_bot.1 d)
    exact (gen s).imp fun a e => (mem_boundaries_iff_class_eq_zero (k.sub (cv.smul a))).2 (sub_eq_zero.2 e)
  · refine (I.mul_unit_mem_iff_mem ((residue_ne_zero_iff_isUnit (r (H (X.act e) j c))).1 (by rwa [← hφ, g₀ (g₂ gc), mul_one]))).1 ((ann _).1 ?_)
    rw [mul_smul, ← hr, ι_π m, ← map_smul, ← map_smul, q, map_zero, map_zero]
  · rw [← map_smul, (ann a).2 q, map_zero]
  · obtain ⟨s, k⟩ := cls_of_d (cyc_bot.1 d)
    obtain ⟨a, rfl⟩ := gen s
    exact (mem_boundaries_iff_class_eq_zero ((k.map _).sub (k.smul _))).2 (by rw [map_smul, hval, smul_comm, sub_self])
  · have o : residue O (lc O θ e) = 1 := by
      have := g₀ (g₂ (g₂ gc))
      rw [ι_π m, ι_π m, π_ι, ← ι_π m, g₀ (g₂ gc)] at this
      simpa using (mul_left_cancel₀ ne this).symm
    have := congrArg (fun x => φ (H m.ι j x)) (hval T)
    simp only [H_comp, map_smul, ← ι_π m] at this
    rw [g₀ (g₂ (g₁ (g₂ gc) t)), g₀ (g₂ gc)] at this
    simpa [o, Algebra.smul_def] using this.symm

theorem core [ArtinSoluble.CA.IsCNL O] (ch : IsCh 𝔐 θ) {F X C : Test → OrdinaryComplexParts O Ω} (fX : ∀ t, (X t).IsFin) (fC : ∀ t, (C t).IsFin) (fF : (F .comp).IsFin) {π : O →+* B}
    (reg : IsSMulRegular O w) (su : Surjective π) (ker : RingHom.ker π = .span {w}) {X₀ C₀ K J k} (f₀ : IsFin X₀) (eX : ((X .ord).bc π).Eqv X₀) (eC : ((C .ord).bc π).Eqv C₀)
    (eK : ((C .ord).bc (residue O)).Eqv K) (cr : Crossing X₀ C₀ 𝔐 (π ∘ θ) j J (π u) k) (tX : InductionComplexes.Tri X₀.op ((X .crit).bc π).op ((X .comp).bc π).op)
    (tC : InductionComplexes.Tri C₀.op ((C .crit).bc π).op ((C .comp).bc π).op) (tK : InductionComplexes.Tri K.op ((C .crit).bc (residue O)).op ((C .comp).bc (residue O)).op)
    (t' : InductionComplexes.Tri ((F .comp).bc (residue O)).op ((X .comp).bc (residue O)).op ((C .comp).bc (residue O)).op) (t : InductionComplexes.Tri (F .crit).op (X .crit).op (C .crit).op)
    (aF : ((F .comp).bc (residue O)).Absent 𝔐 (residue O ∘ θ)) (aC : ((C .comp).bc (residue O)).Absent 𝔐 (residue O ∘ θ))
    (nil : ∃ m : ℕ, ∀ x : (F .crit).X.homology j, u ^ m • x = 0) (line : ∃ z, Unital 𝔐 (residue O ∘ θ) z ∧ ∃ c : Vec K.X j, c.IsProj (K.act z)) :
    ∃ (e : _) (val : Ω → O) (q : Ideal O), q.IsPrime ∧ w ∉ q ∧ Unital 𝔐 θ e ∧ (∀ T ∈ 𝔐, residue O (val T) = residue O (θ T)) ∧
      (∀ z, HomologicalComplex.homologyMap ((F .crit).act z) j = 0 → lc O val z ∈ q) ∧ ∀ {R : Type} [CommRing R] (f : O →+* R) Y, q ≤ RingHom.ker f → ((C .crit).bc f).Eqv Y →
        ∃ c : Vec Y.X j, c.IsProj (Y.act (emap f e)) ∧ ∀ T, c.val (Y.op T) = f (val T) := by
  have := IsLocalHom.of_surjective π su
  have : Finite Test := .of_surjective ![.ord, .comp, .crit] fun | .ord => ⟨0, rfl⟩ | .comp => ⟨1, rfl⟩ | .crit => ⟨2, rfl⟩
  obtain ⟨e, un, pF, pX, pC⟩ : ∃ e, Unital 𝔐 θ e ∧ (F .comp).Prim 𝔐 θ e ∧ (∀ t, (X t).Prim 𝔐 θ e) ∧ ∀ t, (C t).Prim 𝔐 θ e := by
    simpa [Option.forall] using exists_prim (Option.elim · (F .comp) (Sum.elim X C)) (by simp [Option.forall, fX, fC, fF]) ch.one ch.mul
  have bc {Y : OrdinaryComplexParts O Ω} (n : Htpy (Y.act e) 0) {R : Type} [CommRing R] (f : O →+* R) : Htpy ((Y.bc f).act (emap f e)) 0 := by rw [act_baseChange]; simpa using homotopic_tens_map n f
  have nC := (pC _).null residue_surjective aC
  have nX := (pX .comp).null residue_surjective ⟨_, un.map _, fun i => H_null.2 fun x => by
    obtain ⟨g, eg, h⟩ := of_null t' (bc nC _)
    obtain ⟨y, h⟩ := h i x
    have := eg (emap (residue O) e) i y
    rw [h, H_htpy (bc (pF.null residue_surjective aF) _)] at this
    have m := (pX .comp).choose.bc (residue O)
    simp only [ι_π m, ArcCohomologyAlgebra.π_ι m] at this ⊢
    rw [this]; simp [H]⟩
  obtain ⟨v₀, r₀, h₀⟩ := resolves (θ := π ∘ θ) ⟨by simpa using congrArg (ResidueField.map π) ch.one, fun T a U b => by simpa using congrArg (ResidueField.map π) (ch.mul T a U b)⟩
    cr f₀ (un.map π) (((pX _).bc su).eqv eX)
  obtain ⟨I, val, ⟨o, res, hv⟩, sup, flat, red⟩ := r₀.lift (pX .crit).choose (fX _).bd reg su ker tX (bc nX π)
  obtain ⟨c, L⟩ : ∃ c : (X .crit).X.homology j, Line _ e I val c := let ⟨v, d, a, b⟩ := res.3.gen; exists_line o (cyc_bot.1 d) a b fun T => hv T v d
  obtain ⟨m, -⟩ := pC .crit
  obtain ⟨z, uz, l, pr⟩ := line
  have fib (i) (c : O) (y) (h : ∀ x, ∃ a : ResidueField O, H (K.act z) i x = a • residue O c • y) : ∃ v : m.P.X i, ∀ x, x ∈ O ∙ c • v := by
    obtain ⟨v, h⟩ := pull residue_surjective m (((pC _).bc residue_surjective).eqv eK) tK nC uz 1 c y (by simpa only [map_one, one_smul] using h)
    rw [ker_residue] at h
    refine ⟨v, mem_of_nakayama m _ fun x => ?_⟩
    obtain ⟨a, b, h⟩ := h x (m.min _ _ ⟨x, rfl⟩)
    exact Submodule.mem_sup.2 ⟨_, Submodule.mem_span_singleton.2 ⟨a, rfl⟩, _, add_mem h (m.min _ _ ⟨b, rfl⟩), by simp⟩
  have bd (i) (lt : i > j) : ∀ x : m.P.X i, x = 0 := by
    refine (fib i 0 0 fun x => ⟨0, ?_⟩).elim fun _ h => by simpa using h
    obtain ⟨α, β, h⟩ := ParallelLoci.RegularCompressions.exists_null (pr.above i lt) _ rfl
    obtain ⟨y, k⟩ := exists_cls x
    rw [zero_smul]
    exact (k.map _).unique (cls_d _ i (α y)) ((LinearMap.congr_fun h y).trans (by simp [k.d]))
  obtain ⟨v, ε, gen⟩ : ∃ (v : m.P.X j) (ε : _ →ₗ[O] O), ∀ x, ε x • v = x := by
    obtain ⟨y, k⟩ := cls_of_d l.cyc
    obtain ⟨v, h⟩ := fib j 1 y fun x => (exists_cls x).elim fun s q => ⟨l.ℓ s, by rw [ParallelLoci.RegularCompressions.proj_H pr k q, map_one, one_smul]⟩
    have := (m.ff j).2
    obtain ⟨ε, h⟩ := Module.projective_lifting_property (LinearMap.toSpanSingleton O _ ((1 : O) • v)) .id fun x => Submodule.mem_span_singleton.1 (h x)
    exact ⟨_, ε, LinearMap.congr_fun h⟩
  obtain ⟨c', L'⟩ := exists_line (I := (boundary₂ m.P ⊥ j).comap (.toSpanSingleton O _ v)) (val := fun T => ε (((m.ι ≫ (C .crit).op T ≫ m.π).f j).hom v)) m (v := v) (bd _ (lt_add_one j) _)
    (fun y _ => ⟨ε y, by simp [gen]⟩) (fun _ => .rfl) fun T => by simp [gen]
  obtain ⟨k', rfl, hk⟩ : ∃ k', π k' = k ∧ k' • v ∈ boundary₂ m.P ⊥ j := by
    obtain ⟨z, uz, h⟩ := cr.kills
    obtain ⟨k, rfl⟩ := su k
    obtain ⟨_, h⟩ := pull su m (((pC _).bc su).eqv eC) tC nC uz k 0 0 fun x => ⟨0, (h x).trans (zero_smul ..).symm⟩
    obtain ⟨a, b, h⟩ := h v (by rw [bd _ (lt_add_one j) ((m.P.d _ _).hom v)]; exact zero_mem _)
    rw [zero_smul, smul_zero, sub_zero] at h
    exact ⟨k - ε (k • v - (m.P.d _ _).hom b), by rw [π.map_sub, sub_eq_self]; exact Ex.GoodMapLemmas.form ε h, mem_boundaries_bot_iff₄.2 ⟨b, by rw [sub_smul, gen, sub_sub_cancel]; rfl⟩⟩
  obtain ⟨f, h, ef, eh, ex⟩ := mid t
  obtain ⟨r, hr⟩ := L'.gen (H h j c)
  rw [eh, L.fix] at hr
  have out {a : O} (b : a • v ∈ boundary₂ m.P ⊥ j) : H h j (a • c) = 0 := by rw [map_smul, hr, smul_comm, (L'.ann a).2 b, smul_zero]
  obtain ⟨n, nil⟩ := nil
  have le {x} (m : x ∈ I) : π x ∈ J := sup.le (Ideal.mem_sup_left m)
  have dep (n : ℕ) : ∀ x, π u ^ n * x ∈ J → π k' * x ∈ J → x ∈ J := by
    induction n with
    | zero => exact fun x h _ => by simpa using h
    | succ n ih => exact fun x a b => cr.depth x (ih _ (by rwa [← mul_assoc, ← pow_succ]) (mul_left_comm (π u) _ _ ▸ J.mul_mem_left _ b)) b
  obtain ⟨q, pq, wq, qu, qk⟩ := exists_prime (u := u ^ n) (k := k') flat (fun h => cr.u_ne ⟨n, by simpa using le h⟩) (fun h => cr.k_ne (le h))
    fun x a b => sup.ge (dep n _ (by simpa using le a) (by simpa using sup.le b))
  have mem {a : O} (z : H h j (a • c) = 0) : a ∈ q := qu _ ((L.ann _).1 ((ex _ _ z).elim fun y e => by rw [mul_smul, ← e, ← map_smul, nil, map_zero]))
  refine ⟨e, val, q, pq, wq, un, fun T t => (ResidueField.map π).injective ?_, fun z o => qk _ ((L.ann _).1 ?_), fun g Y l eq => ?_⟩
  · exact (Ideal.Quotient.eq.2 (le_maximalIdeal (J := J) (fun e => cr.k_ne (e ▸ trivial)) (red T))).trans (h₀ T t)
  · obtain ⟨y, s⟩ := ex _ _ (out hk)
    have : lc O val z • c = H ((X .crit).act e) j (H ((X .crit).act z) j c) := by
      rw [H_act _ z]; simp only [map_sum, map_smul, L.val, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_smul, smul_assoc]
    rw [mul_smul, this, ← map_smul, ← map_smul, ← s, ef, H_null.1 o, map_zero, map_zero]
  · refine (exists_vec m bd gen (fun a b => l (mem (out b))) eq).imp fun _ s => ⟨s.1, fun T => (s.2 T).trans ((RingHom.sub_mem_ker_iff g).1 (l (mem ?_)))⟩
    rw [sub_smul, map_sub, ← L.val, ← eh, ← eh.op, map_smul, hr, map_smul, map_smul, L'.val, smul_comm, sub_self]

end ArcCohomologyAlgebra

end ArtinAllFields.EF.RankInduction₂.Purity₃.ArcLemmas
