import Gln.ArtinConjecture.AllFields.Lifts.LiftingRing.Duality.FiniteQuotientLimit
import Gln.ArtinConjecture.AllFields.GaloisPoints.DualCocycles.TopologicalGenerators
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
noncomputable section
open scoped Classical Matrix
namespace ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality
open ArtinSoluble ArtinSoluble.CA Gal Function
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A k X Y T ι : Type} [CommRing A] [AddCommGroup X] [Module A X]
  [AddCommGroup Y] [Module A Y] [Fintype ι] [DecidableEq ι] [Field k] [Algebra A k] {ρ : MatRep F.G ι A} {J : Finset F.Prime} {d : Set (ι → A)}

variable (A X) in
theorem exists_split [IsDomain A] [Module.Finite A X] : ∃ s ≠ (0 : A), ∃ (n : ℕ) (l : Fin n → X →ₗ[A] A) (b : Fin n → X), ∀ x, s • x = ∑ j, l j x • b j := by
  obtain ⟨b, li⟩ := exists_linearIndependent_of_le_finrank (R := A) (M := X) le_rfl
  have := (Submodule.span A (.range b)).finrank_quotient_add_finrank
  rw [finrank_span_eq_card li, Fintype.card_fin, add_eq_right, Module.finrank_eq_zero_iff_isTorsion] at this
  obtain ⟨s, ann, ne⟩ := Submodule.annihilator_top_inter_nonZeroDivisors this
  let f : X →ₗ[A] Submodule.span A (.range b) := (s • LinearMap.id).codRestrict _ fun x =>
    (Submodule.Quotient.mk_eq_zero _).1 (Submodule.mem_annihilator.1 ann (Submodule.Quotient.mk x) trivial)
  refine ⟨s, nonZeroDivisors.ne_zero ne, _, fun j => (Module.Basis.span li).coord j ∘ₗ f, fun j => Module.Basis.span li j, fun x => ?_⟩
  exact (congrArg Subtype.val ((Module.Basis.span li).sum_repr (f x))).symm.trans (Submodule.coe_sum ..)

def dot : (ι → X) →ₗ[A] (ι → A) →ₗ[A] X := Fintype.bilinearCombination A A

theorem dot_eq (x : ι → X) (a : ι → A) : dot x a = ∑ i, a i • x i := rfl
theorem dot_map (f : X →ₗ[A] Y) (x : ι → X) (a : ι → A) : dot (f.compLeft ι x) a = f (dot x a) := by simp [dot_eq]

theorem dot_act (g) (x : ι → X) (a : ι → A) : dot (ρ.tensor X g x) a = dot x (a ᵥ* ρ g) := by
  simp only [dot_eq, MatRep.tensor_apply, mvec, Matrix.vecMul, dotProduct, Finset.smul_sum, Finset.sum_smul, smul_smul]; exact Finset.sum_comm

theorem map_act (f : X →ₗ[A] Y) (g x) : f.compLeft ι (ρ.tensor X g x) = ρ.tensor Y g (f.compLeft ι x) := funext (map_matVec f _ _)

variable (X d) in
def perp : Submodule A (ι → X) := ⨅ l ∈ d, LinearMap.ker (dot.flip l)

theorem mem_perp {x} : x ∈ perp X d ↔ ∀ l ∈ d, dot x l = 0 := by simp [perp]

variable (S ρ J) in
def IsSelmerCocycle₂ (y : F.G → ι → X) : Prop :=
  IsContCocycle A (ρ.tensor X) (inertiaOff F.G S.set) y ∧ ∀ v ∈ S.primes \ J, ∃ m, ∀ g ∈ Dec v, y g = ρ.tensor X g m - m

theorem IsSelmerCocycle₂.map {y : F.G → ι → X} (h : IsSelmerCocycle₂ S ρ J y) (f : X →ₗ[A] Y) : IsSelmerCocycle₂ S ρ J fun g => f.compLeft ι (y g) :=
  ⟨⟨fun a b => by rw [h.1.mul, map_add, map_act], h.1.cont.map _, fun g hg => by rw [h.1.unr g hg, map_zero]⟩,
    fun v hv => (h.2 v hv).elim fun m e => ⟨f.compLeft ι m, fun g hg => by simp only [e g hg, map_sub, map_act]⟩⟩

variable (S X ρ J d) in
def triv : Submodule A (F.G → ι → X) where
  carrier := {y | ∃ m, ∀ g a, Test S J (perp A d) g a → dot (y g) a = dot m (ρ.tensor A g⁻¹ a - a)}
  zero_mem' := ⟨0, by simp⟩
  add_mem' := fun ⟨m, e⟩ ⟨m', e'⟩ => ⟨m + m', fun g a t => by simp only [Pi.add_apply, map_add, LinearMap.add_apply, e g a t, e' g a t]⟩
  smul_mem' := fun r _ ⟨m, e⟩ => ⟨r • m, fun g a t => by simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, e g a t]⟩

theorem triv_map {y} {s : A} (h : s • y ∈ triv S X ρ J d) (f : X →ₗ[A] Y) : s • (fun g => f.compLeft ι (y g)) ∈ triv S Y ρ J d :=
  h.elim fun m e => ⟨f.compLeft ι m, fun g a t => by rw [Pi.smul_apply, ← map_smul, dot_map, dot_map]; exact congrArg f (e g a t)⟩

theorem exists_lattice [TopologicalSpace T] {h : T → ι → k} (c : IsCont A h) : ∃ P : Submodule A k, P.FG ∧ ∀ t i, h t i ∈ P := by
  choose P fg m _ using c.apply
  exact ⟨⨆ i, P i, Submodule.fg_iSup _ fg, fun t i => Submodule.mem_iSup_of_mem i (m i t)⟩

def ret (P : Submodule A k) (x : ι → k) (i : ι) : P := if h : x i ∈ P then ⟨_, h⟩ else 0

variable {P : Submodule A k} {D : Subgroup F.G} {f : F.G → F.G → ι → k}

theorem inc_ret {x : ι → k} (h : ∀ i, x i ∈ P) : P.subtype.compLeft ι (ret P x) = x := funext fun i => by simp [ret, h]
theorem inc_inj : Injective (P.subtype.compLeft ι) := P.subtype_injective.comp_left

theorem exists_div (inj : Injective (algebraMap A k)) (P : Submodule A k) {s : A} (ne : s ≠ 0) :
    ∃ φ : P →ₗ[A] k, ∀ x : ι → k, (∀ i, x i ∈ P) → φ.compLeft ι (s • ret P x) = x :=
  ⟨(algebraMap A k s)⁻¹ • P.subtype, fun x h => funext fun i => show _ * (s • (ret P x i).1) = _ by
    simp [ret, h, Algebra.smul_def, (map_ne_zero_iff _ inj).2 ne]⟩

theorem Bd.map {c u} (h : Bd (ρ.tensor X) c D u) (φ : X →ₗ[A] k) (e : ∀ g ∈ D, ∀ h ∈ D, φ.compLeft ι (c g h) = f g h) :
    Bd (ρ.tensor k) f D fun g => φ.compLeft ι (u g) := ⟨h.1.map _, fun a ha b hb => by rw [← e a ha b hb, h.2 a ha b hb, map_add, map_sub, map_act]⟩

variable [IsCNL A]

theorem cont_ret [TopologicalSpace T] {h : T → ι → k} (c : IsCont A h) (m : ∀ t i, h t i ∈ P) : IsCont A fun t => ret P (h t) :=
  .of_injective _ inc_inj (c.congr fun t => (inc_ret (m t)).symm)

theorem Cyc.ret (h : Cyc (ρ.tensor k) f D) (m : ∀ g ∈ D, ∀ h ∈ D, ∀ i, f g h i ∈ P) : Cyc (ρ.tensor P) (fun g h => ret P (f g h)) D :=
  ⟨cont_ret h.1 fun g => m _ g.1.2 _ g.2.2, fun a ha b hb c hc => inc_inj (by
    rw [map_add, map_add, map_act, inc_ret (m _ (mul_mem ha hb) c hc), inc_ret (m a ha b hb), inc_ret (m b hb c hc), inc_ret (m a ha _ (mul_mem hb hc))]
    exact h.2 a ha b hb c hc)⟩

variable (J) in
theorem exists_univ (hρ : ρ.IsRep A S.set) : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module A X) (_ : Module.Finite A X) (U : F.G → ι → X), IsSelmerCocycle₂ S ρ J U ∧
    ∀ {Y : Type} [AddCommGroup Y] [Module A Y] {y : F.G → ι → Y}, IsSelmerCocycle₂ S ρ J y → ∃ f : X →ₗ[A] Y, (fun g => f.compLeft ι (U g)) = y := by
  obtain ⟨X, _, _, _, U, hU, univ⟩ : ∃ (X : Type) (_ : AddCommGroup X) (_ : Module A X) (_ : Module.Finite A X) (U : F.G → ι → X), IsSelmerCocycle₂ S ρ S.primes U ∧
      ∀ {Y : Type} [AddCommGroup Y] [Module A Y] {y : F.G → ι → Y}, IsSelmerCocycle₂ S ρ J y → ∃ f : X →ₗ[A] Y, (fun g i => f (U g i)) = y := by
    obtain ⟨_, _, D, u, -, P, -⟩ := hρ.exists_presents_Z1 (E.complex.mono F.le) S.isLevel
    exact ⟨RowCoker D, _, _, inferInstance, _, ⟨P.univ_mem, by simp⟩, fun {Y} _ _ _ h => ((P.represents Y).surjOn h.1).imp fun _ e => e.2⟩
  let e (v : ↥(S.primes \ J)) (i : ι) : X × (↥(S.primes \ J) × ι →₀ A) := (0, .single (v, i) 1)
  let R := Submodule.span A {z | ∃ v : ↥(S.primes \ J), ∃ g ∈ Dec v.1, ∃ i, z = (U g i, 0) - (mvec (ρ g) (e v) i - e v i)}
  refine ⟨_ ⧸ R, _, _, inferInstance, _, ⟨(hU.map (R.mkQ ∘ₗ .inl _ _ _)).1, fun v hv => ⟨R.mkQ.compLeft ι (e ⟨v, hv⟩), fun g hg => ?_⟩⟩, fun {Y} _ _ y h => ?_⟩
  · rw [← map_act, ← map_sub]
    exact funext fun i => (Submodule.Quotient.eq R).2 (Submodule.subset_span ⟨⟨v, hv⟩, g, hg, i, rfl⟩)
  obtain ⟨f, rfl⟩ := univ h
  choose m hm using fun v : ↥(S.primes \ J) => h.2 v v.2
  refine ⟨R.liftQ (f.coprod (Finsupp.linearCombination A fun z => m z.1 z.2)) (Submodule.span_le.2 ?_), funext₂ fun g i => by simp⟩
  rintro _ ⟨v, g, hg, i, rfl⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, map_sub, map_matVec, sub_eq_zero]
  simpa [e] using congrFun (hm v g hg) i

variable [IsDomain A] (inj : Injective (algebraMap A k)) (hρ : ρ.IsRep A S.set)
include inj hρ

theorem exists_uniform (dual : ∀ y, IsSelmerCocycle₂ S ρ.dual J y → y ∈ triv S k ρ J d) :
    ∃ s ≠ (0 : A), ∀ {Y : Type} [AddCommGroup Y] [Module A Y] {y}, IsSelmerCocycle₂ S ρ.dual J y → s • y ∈ triv S Y ρ J d := by
  have one {y} (h : IsSelmerCocycle₂ S ρ.dual J y) : ∃ t ≠ (0 : A), t • y ∈ triv S A ρ J d := by
    obtain ⟨m, e⟩ := dual _ (h.map (Algebra.linearMap A k))
    obtain ⟨W, _, o, ho, m, rfl⟩ : ∃ (W : Submodule A k) (_ : Module.Finite A W) (o : W), o.1 = 1 ∧ ∃ m', W.subtype.compLeft ι m' = m :=
      ⟨_, .span_of_finite A ((Set.finite_range m).insert 1), ⟨1, Submodule.subset_span (.inl rfl)⟩, rfl, _, inc_ret fun i => Submodule.subset_span (.inr ⟨i, rfl⟩)⟩
    obtain ⟨s, ne, n, l, b, sp⟩ := exists_split A W
    obtain ⟨j, hj⟩ : ∃ j, l j o ≠ 0 := not_forall.1 fun z => ne (inj (by simpa [z, ho, Algebra.smul_def] using congrArg Subtype.val (sp o)))
    refine ⟨_, hj, (l j).compLeft ι m, fun g a t => ?_⟩
    have : dot (y g) a • o = dot m (ρ.tensor A g⁻¹ a - a) := W.subtype_injective (by
      rw [← dot_map W.subtype, ← e g a t, dot_map]; simp [ho, Algebra.smul_def])
    rw [dot_map, ← this]; simp [mul_comm]
  obtain ⟨X, _, _, _, U, hU, univ⟩ := exists_univ J hρ.dual
  obtain ⟨s, ne, n, l, b, sp⟩ := exists_split A X
  choose t ht m using fun j => one (hU.map (l j))
  refine ⟨(∏ j, t j) * s, mul_ne_zero (Finset.prod_ne_zero_iff.2 fun j _ => ht j) ne, fun {Y} _ _ y h => ?_⟩
  obtain ⟨f, rfl⟩ := univ h
  refine triv_map ?_ f
  rw [mul_smul, show s • U = ∑ j, fun g => (LinearMap.toSpanSingleton A X (b j)).compLeft ι ((l j).compLeft ι (U g)) by ext; simp [sp], Finset.smul_sum]
  exact sum_mem fun j hj => by rw [← Finset.prod_erase_mul _ _ hj, mul_smul]; exact Submodule.smul_mem _ _ (triv_map (m j) _)

variable (X) in
theorem exists_kills [Module.Finite A X] (dual : ∀ y, IsSelmerCocycle₂ S ρ.dual J y → y ∈ triv S k ρ J d) : ∃ s ≠ 0, Kills S (ρ.tensor X) J s (perp X d) := by
  obtain ⟨t, ht, all⟩ := exists_uniform inj hρ dual
  obtain ⟨s, ne, n, l, b, sp⟩ := exists_split A X
  refine ⟨t * s, mul_ne_zero ht ne, fun Y _ _ y lc sel => ?_⟩
  have val (φ : (ι → X) →ₗ[A] Y) (x) (a : ι → A) : dot (fun i => φ (Pi.single i x)) a = φ fun i => a i • x :=
    (dot_map φ (Pi.single · x) a).trans (congrArg φ (by ext; simp [dot_eq, Pi.single_apply]))
  have act (φ : (ι → X) →ₗ[A] Y) (x g i) : ρ.dual.tensor Y g (fun i => φ (Pi.single i x)) i = φ (ρ.tensor X g⁻¹ (Pi.single i x)) :=
    (val φ x _).trans (congrArg φ (by ext; simp [mvec, Pi.single_apply]))
  have this (x) : IsSelmerCocycle₂ S ρ.dual J fun g i => y g (Pi.single i x) :=
    ⟨⟨fun g h => funext fun i => by rw [Pi.add_apply, act, sel.mul], .of_isLocallyConstant (lc.comp fun φ i => φ (Pi.single i x)),
      fun g hg => funext fun _ => sel.unr g hg _⟩, fun v hv => (sel.loc v hv).elim fun m e =>
      ⟨fun i => m (Pi.single i x), fun g hg => funext fun i => by rw [Pi.sub_apply, act]; exact e g hg _⟩⟩
  choose m hm using fun j => all (this (b j))
  refine ⟨∑ j, dot (m j) ∘ₗ (l j).compLeft ι, fun g x test => ?_⟩
  have this (j) := hm j g ((l j).compLeft ι x) (test.imp_left fun h => mem_perp.2 fun a ha => by rw [dot_map, mem_perp.1 h a ha, map_zero])
  simp only [Pi.smul_apply, map_smul, LinearMap.smul_apply, val, map_sub] at this
  simp only [LinearMap.sum_apply, LinearMap.comp_apply, ← Finset.sum_sub_distrib, map_act, ← this]
  rw [← Finset.smul_sum, ← map_sum, mul_smul, map_smul]
  exact congrArg (t • y g ·) (by ext; simp [sp])

variable [ResFin p A] [CharP k p]

theorem isMod : IsMod S (ρ.tensor X) :=
  ⟨hρ.cont.orbit, inj (by simp), fun g hg x => by ext; simp [hρ.unr g hg, mvec, Matrix.one_apply]⟩

theorem field_local {v : F.Prime} (h : Cyc (ρ.tensor k) f (Dec v)) (inv : ∀ m, (∀ g ∈ Dec v, m ᵥ* ρ g = m) → m = 0) : ∃ u, Bd (ρ.tensor k) f (Dec v) u := by
  obtain ⟨P, fg, m⟩ := exists_lattice h.1
  replace m (a ha b hb) := m (⟨a, ha⟩, ⟨b, hb⟩)
  have := Module.Finite.iff_fg.2 fg
  let R := sInf {U : Submodule A (ι → P) | ∀ g ∈ Dec v, ∀ x, ρ.tensor P g x - x ∈ U}
  obtain ⟨s, ne, n, l, b, sp⟩ := exists_split A (_ ⧸ R)
  have z (φ : (ι → P) →ₗ[A] A) (h : ∀ g ∈ Dec v, ∀ x, φ (ρ.tensor P g x) = φ x) : φ = 0 := LinearMap.pi_ext fun i x =>
    congrFun (inv (fun i => φ (Pi.single i x)) fun g hg => funext fun i => by
      rw [← h g hg (Pi.single i x), ← Matrix.mulVec_transpose]
      exact (dot_map φ (Pi.single · x) _).trans (congrArg φ (funext fun _ => by simp [dot_eq, mvec, Pi.single_apply]))) i
  replace z (j x) : l j (R.mkQ x) = 0 := LinearMap.congr_fun (z (l j ∘ₗ R.mkQ) fun g hg x =>
    congrArg (l j) ((Submodule.Quotient.eq R).2 (Submodule.mem_sInf.2 fun _ h => h g hg x))) x
  obtain ⟨u, hu⟩ := (isMod inj hρ).exists_local (s := s) (h.ret m) fun U hU x => (sInf_le hU : R ≤ U)
    ((Submodule.Quotient.mk_eq_zero R).1 ((sp (R.mkQ x)).trans (by simp only [z, zero_smul, Finset.sum_const_zero])))
  obtain ⟨φ, e⟩ := exists_div (ι := ι) inj P ne
  exact ⟨_, hu.map φ fun a ha b hb => e _ (m a ha b hb)⟩

theorem field_global (h : Cyc (ρ.tensor k) f ⊤) (lev : ∀ i ∈ inertiaOff F.G S.set, ∀ g h, f (g * i) h = f g h ∧ f g (h * i) = f g h)
    {u : F.Prime → F.G → ι → k} (loc : ∀ v ∈ S.primes, Bd (ρ.tensor k) f (Dec v) (u v)) (le : J ⊆ S.primes)
    (hd : ∀ l ∈ d, (∀ g, l ᵥ* ρ g = l) ∧ (∀ g h, dot (f g h) l = 0) ∧ ∀ v ∈ J, ∀ g ∈ Dec v, dot (u v g) l = 0)
    (dual : ∀ y, IsSelmerCocycle₂ S ρ.dual J y → y ∈ triv S k ρ J d) : ∃ x, Bd (ρ.tensor k) f ⊤ x ∧ (∀ i ∈ inertiaOff F.G S.set, ∀ g, x (g * i) = x g) ∧
      ∀ v ∈ J, ∃ m, ∀ g ∈ Dec v, x g = u v g + (ρ.tensor k g m - m) := by
  obtain ⟨P, fg, m, mu⟩ : ∃ P : Submodule A k, P.FG ∧ (∀ g h i, f g h i ∈ P) ∧ ∀ v ∈ S.primes, ∀ g ∈ Dec v, ∀ i, u v g i ∈ P := by
    obtain ⟨P, fg, m⟩ := exists_lattice h.1
    choose Q fg' m' using fun v : S.primes => exists_lattice (loc v v.2).1
    exact ⟨_, fg.sup (Submodule.fg_iSup _ fg'), fun g h i => Submodule.mem_sup_left (m (⟨g, trivial⟩, ⟨h, trivial⟩) i),
      fun v hv g hg i => Submodule.mem_sup_right (Submodule.mem_iSup_of_mem _ (m' ⟨v, hv⟩ ⟨g, hg⟩ i))⟩
  have := Module.Finite.iff_fg.2 fg
  obtain ⟨s, ne, kill⟩ := exists_kills P inj hρ dual
  have mem {x : ι → k} (m : ∀ i, x i ∈ P) (h : ∀ l ∈ d, dot x l = 0) : ret P x ∈ perp P d :=
    mem_perp.2 fun l hl => P.subtype_injective (by rw [← dot_map, inc_ret m, h l hl, map_zero])
  obtain ⟨x, hx, unr, str⟩ := (isMod inj hρ).exists_global (h.ret fun g _ h _ => m g h) (fun i hi g h => by simp only [lev i hi, and_self])
    (t := fun v g => ret P (u v g)) (fun v hv => ⟨cont_ret (loc v hv).1 fun g => mu v hv g g.2, fun a ha b hb => inc_inj (by
      rw [map_add, map_sub, map_act, inc_ret (m a b), inc_ret (mu v hv a ha), inc_ret (mu v hv b hb), inc_ret (mu v hv _ (mul_mem ha hb))]
      exact (loc v hv).2 a ha b hb)⟩) le kill
    (fun g x => mem_perp.2 fun l hl => by rw [map_sub, LinearMap.sub_apply, dot_act, (hd l hl).1, sub_self])
    (fun g h => mem (m g h) fun l hl => (hd l hl).2.1 g h) fun v hv g hg => mem (mu v (le hv) g hg) fun l hl => (hd l hl).2.2 v hv g hg
  obtain ⟨φ, e⟩ := exists_div (ι := ι) inj P ne
  refine ⟨_, hx.map φ fun a _ b _ => e _ (m a b), fun i hi g => congrArg _ (unr i hi g), fun v hv => (str v hv).elim fun z hz => ⟨-φ.compLeft ι z, fun g hg => ?_⟩⟩
  have := congrArg (φ.compLeft ι) (hz g hg)
  rw [map_sub, map_sub, map_act, e _ (mu v (le hv) g hg)] at this
  rw [map_neg]; linear_combination -this

omit inj hρ [IsDomain A] [CharP k p] in
theorem exists_image {r : MatRep F.G ι k} (hr : r.IsRep A S.set) (int : ∀ g i l, r g i l ∈ (algebraMap A k).range) :
    ∃ (B : Type) (_ : CommRing B) (_ : IsDomain B) (_ : IsCNL B) (_ : ResFin p B) (_ : Algebra B k) (ρ : MatRep F.G ι B), Injective (algebraMap B k) ∧
      ρ.IsRep B S.set ∧ (∀ x ∈ (algebraMap A k).range, ∃ y, algebraMap B k y = x) ∧ (∀ {T : Type} [TopologicalSpace T] {h : T → ι → k}, IsCont A h ↔ IsCont B h) ∧
      (∀ g x, ρ.tensor k g x = r g *ᵥ x) ∧ (∀ g x, ρ.dual.tensor k g x = x ᵥ* r g⁻¹) ∧ ∀ g l, algebraMap B k ∘ (l ᵥ* ρ g) = algebraMap B k ∘ l ᵥ* r g := by
  obtain ⟨B, _, _, _, _, su, inj⟩ : ∃ (B : Type) (_ : CommRing B) (_ : Algebra A B) (_ : Algebra B k) (_ : IsScalarTower A B k),
      Surjective (algebraMap A B) ∧ Injective (algebraMap B k) :=
    ⟨(⊥ : Subalgebra A k), inferInstance, inferInstance, inferInstance, inferInstance, fun x => (Algebra.mem_bot.1 x.2).imp fun _ e => Subtype.ext e,
      Subtype.val_injective⟩
  have := inj.isDomain
  have := isCNL_of_surjective_of_nontrivial _ su
  have := su.isLocalHom
  have pm : (p : B) ∈ nonunits B := map_natCast (algebraMap A B) p ▸ map_nonunit (algebraMap A B) _ hr.p_mem
  have range : ∀ x ∈ (algebraMap A k).range, ∃ y, algebraMap B k y = x := fun _ ⟨a, e⟩ => ⟨_, (IsScalarTower.algebraMap_apply A B k a).symm.trans e⟩
  have mi : Injective ((algebraMap B k).mapMatrix (m := ι)) := Matrix.map_injective inj
  obtain ⟨ρ, e⟩ : ∃ ρ : MatRep F.G ι B, ∀ g, (algebraMap B k).mapMatrix (ρ g) = r g := by
    have this (g) : ∃ m, (algebraMap B k).mapMatrix m = r g := by choose m e using fun i l => range _ (int g i l); exact ⟨.of m, Matrix.ext e⟩
    choose ρ e using this
    exact ⟨⟨⟨ρ, mi (by simp only [e, map_one])⟩, fun _ _ => mi (by simp only [e, map_mul])⟩, e⟩
  have := ResFin.finite p A
  refine ⟨B, _, ‹_›, ‹_›, ⟨.of_surjective _ (Ideal.quotientMap_surjective (H := IsCont.jacobson_le _) su), pm⟩, _, ρ, inj,
    ⟨pm, fun i j => (Det.isCont_surj su).1 (.of_injective (IsScalarTower.toAlgHom A B k).toLinearMap inj ((hr.cont i j).congr fun g => by rw [← e]; rfl)),
      fun g hg => mi (by rw [e, hr.unr g hg, map_one])⟩, range, Det.isCont_surj su, ?_, ?_, ?_⟩ <;> intros <;> ext <;>
    simp [← e, mvec, Matrix.mulVec, Matrix.vecMul, dotProduct, Algebra.smul_def, mul_comm]

end ArtinAllFields.GaloisLifts.LiftingRing.DegreeTwoDuality
