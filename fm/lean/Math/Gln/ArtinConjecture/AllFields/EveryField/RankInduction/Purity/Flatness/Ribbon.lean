import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.Flatness.PerfectComplex
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Ribbons
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Purity.OperatorAlgebra
import Gln.ArtinConjecture.AllFields.RigidSpaces.RegularLocalRings
noncomputable section
namespace ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity
open CategoryTheory Function ArtinAllFields.OperatorCalculus IsLocalRing ModuleAnnihilators
variable {U T R k k₁ k₂ L H : Type} {Ω : Type*} [CommRing U] [CommRing T] [CommRing R] [Field k] [Field k₁] [Field k₂] [Ring Ω]

theorem ev_inl {B : Type} [Ring B] [Algebra R B] (φ : U →+* T) (g : T →+* R) (ρ : L ⊕ H → B) :
    (ev g ρ).comp (ev φ fun l => TowerConstituents.X T (.inl l)) = ev (g.comp φ) fun l => ρ (.inl l) := by
  refine TowerConstituents.ext (fun _ => ?_) fun _ => ?_ <;> simp only [RingHom.comp_apply, TowerConstituents.ev_C, TowerConstituents.ev_X]

theorem ev_comp (φ : U →+* T) (x : T →+* R) (ρ : L → T) : x.comp (ev φ ρ) = ev (x.comp φ) fun l => x (ρ l) := (TowerConstituents.ev_char (B := R) x).symm

theorem rel_of {B : Type} [Ring B] [Algebra R B] {s : U →+* T} {v : L → T} {g : U →+* R} {ρ : L → B} (h : ∀ f, ev s v f = 0 → ev g ρ f = 0) {a c l}
    (e : s c * v l = s a) : g c • ρ l = g a • 1 := by
  have := h (algebraMap U (Pol U L) c * TowerConstituents.X U l - algebraMap U (Pol U L) a)
  simp only [RingHom.map_sub, RingHom.map_mul, TowerConstituents.ev_C, TowerConstituents.ev_X, sub_eq_zero] at this
  rw [Algebra.smul_def, this e, Algebra.algebraMap_eq_smul_one]

theorem sub_tri {V : Type} [AddCommGroup V] [Module k V] {ρ : L → Module.End k V} (s : Algebra.adjoin k (Set.range ρ) = ⊤)
    {A B C : ArtinAllFields.OperatorCalculus.Cx k} {a b c} (ops : L → Ω) (t : InductionComplexes.Tri (ι := Ω) (A := A) (B := B) (C := C) a b c) :
    Sub B (fun l => b (ops l)) ρ → Sub A (fun l => a (ops l)) ρ ∨ Sub C (fun l => c (ops l)) ρ := by
  rintro ⟨j, N, π, top, st⟩
  obtain ⟨f, g, cm, ex⟩ := t
  obtain ⟨_, -, ex, -⟩ := ex j
  let h {X Y : ArtinAllFields.OperatorCalculus.Cx k} (f : X ⟶ Y) := (HomologicalComplex.homologyMap f j).hom
  have sq {X Y : ArtinAllFields.OperatorCalculus.Cx k} {f : X ⟶ Y} {a b} (e : Htpy (a ≫ f) (f ≫ b)) (x) : h f (h a x) = h b (h f x) := by
    simpa [HomologicalComplex.homologyMap_comp, h] using congrArg (·.hom x) (e.some.homologyMap_eq j)
  by_cases! z : ∀ x, h f x ∈ N → π (h f x) = 0
  · obtain ⟨γ, e⟩ := ModuleAnnihilators.exists_inv (h g ∘ₗ N.subtype)
    have e (x) (m : x ∈ N) : π (γ (h g x)).1 = π x := by
      obtain ⟨y, (e : h f y = _)⟩ := (ex (x - (γ (h g x)).1)).1 (e ⟨x, m⟩)
      have := z y (by rw [e]; exact sub_mem m (γ _).2)
      rwa [e, map_sub, sub_eq_zero, eq_comm] at this
    refine .inr ⟨j, N.map (h g), π ∘ₗ N.subtype ∘ₗ γ, eq_top_mono ?_ top, ?_⟩
    · rintro _ ⟨x, m, rfl⟩; exact ⟨_, ⟨x, m, rfl⟩, e x m⟩
    · rintro l _ ⟨x, m, rfl⟩
      have := sq (cm (ops l)).2 x
      exact ⟨⟨_, (st l x m).1, this⟩, show π (γ (h (c _) (h g x))).1 = ρ l (π (γ (h g x)).1) by rw [← this, e _ (st l x m).1, e x m]; exact (st l x m).2⟩
  · have st' (l x) (m : h f x ∈ N) : h f (h (a (ops l)) x) ∈ N ∧ π (h f (h (a (ops l)) x)) = ρ l (π (h f x)) := by rw [sq (cm _).1]; exact st l _ m
    refine .inl ⟨j, N.comap (h f), π ∘ₗ h f, eq_top_iff.2 fun v _ => ?_, st'⟩
    have (F) (m : F ∈ Algebra.adjoin k (Set.range ρ)) : ∀ v ∈ (N.comap (h f)).map (π ∘ₗ h f), F v ∈ (N.comap (h f)).map (π ∘ₗ h f) := by
      induction m using Algebra.adjoin_induction with
      | mem F m => obtain ⟨l, rfl⟩ := m; rintro _ ⟨x, m, rfl⟩; exact ⟨_, st' l x m⟩
      | algebraMap r => exact fun v m => Submodule.smul_mem _ r m
      | add _ _ _ _ i j => exact fun v m => add_mem (i v m) (j v m)
      | mul _ _ _ _ i j => exact fun v m => i _ (j v m)
    obtain ⟨x, m, n⟩ := z
    obtain ⟨ℓ, e⟩ := Module.Projective.exists_dual_eq_one k n
    have := this (ℓ.smulRight v) (s.ge trivial) (π (h f x)) ⟨x, m, rfl⟩
    rwa [LinearMap.smulRight_apply, e, one_smul] at this

section
variable {I : ℕ → Ideal U} {K J 𝔭 : Ideal U} {w : U} {φ : U →+* T} {x : T →+* R} {g : U →+* R} {m : ℕ}

theorem At.ext (h : At 𝔭 φ) {y : T →+* R} (e : ∀ r, x (φ r) = y (φ r)) (t) : x t = y t := by
  obtain ⟨r, c, n, k⟩ := h.surj t
  have := e r
  rw [← k, map_mul, map_mul, e] at this
  exact ((h.unit.2 n).map y).mul_left_cancel this

theorem at_iff (γ : LocalRingUniversalProperty.IsGerm K 𝔭 φ) (pr : J.IsPrime) (l : K ≤ J) (l' : J ≤ 𝔭) : At (J.map φ) x ↔ At J (x.comp φ) := by
  have mem {r} := (γ.mem_prime (r := r) pr l l').not
  refine ⟨fun h => ⟨h.unit.trans mem, fun y => ?_⟩, fun h => ⟨fun {t} => ?_, fun y => let ⟨r, c, n, e⟩ := h.surj y; ⟨_, _, mem.2 n, e⟩⟩⟩
  · obtain ⟨r, c, n, e⟩ := h.surj y
    obtain ⟨⟨r', u, nu, er⟩, c', v, nv, ec⟩ := And.intro (γ.surj r) (γ.surj c)
    refine ⟨v * r', u * c', pr.mul_notMem (fun m => nu (l' m)) (mem.1 (by rwa [← ec, Ideal.unit_mul_mem_iff_mem _ (γ.unit.2 nv)])), ?_⟩
    simp only [RingHom.comp_apply, map_mul, ← er, ← ec, ← e]; ring
  · obtain ⟨r, u, un, rfl⟩ := γ.assoc t
    rw [Ideal.unit_mul_mem_iff_mem _ un, mem, ← h.unit]; simp [un.map x]

theorem dvd_iff (ribbonData : IsRibbon w I J) (h : At J g) (z : ∀ r, g r = 0 ↔ r ∈ I m) {n} (l : n ≤ m) {r} : g w ^ n ∣ g r ↔ r ∈ I n := by
  refine ⟨fun ⟨y, e⟩ => ?_, fun e => ?_⟩
  · obtain ⟨a, c, nc, k⟩ := h.surj y
    refine ribbonData.cancel _ _ c nc (((I n).sub_mem_iff_left ((ribbonData.pow_mul n 0 a).2 (by simp [ribbonData.zero]))).1 (ribbonData.anti l ((z _).1 ?_)))
    simp only [map_sub, map_mul, map_pow, e, ← k]; ring
  · obtain ⟨c, nc, s, e⟩ := (LocalRingUniversalProperty.sat_sup ribbonData.prime).1 (ribbonData.le_sat ribbonData.flat ribbonData.prime n m e)
    exact (h.unit.2 nc).dvd_mul_left.1 ⟨g s, by simpa [sub_eq_zero] using (z _).2 e⟩

theorem At.span {M N : Type} [AddCommGroup M] [Module U M] [AddCommGroup N] [Module R N] (h : At J g) (F : M →ₛₗ[g] N) {v} (m : v ∈ Submodule.span R (Set.range F)) :
    ∃ a, ∃ u : R, v = u • F a := by
  suffices ∃ a c, IsUnit (g c) ∧ F a = g c • v from this.imp fun a ⟨c, u, e⟩ => u.exists_left_inv.imp fun u k => by rw [e, smul_smul, k, one_smul]
  induction m using Submodule.span_induction with
  | mem v m => exact Exists.imp (fun a e => ⟨1, by simpa⟩) m
  | zero => exact ⟨0, 1, by simp⟩
  | add _ _ _ _ i j =>
    obtain ⟨⟨a, c, u, e⟩, a', c', u', e'⟩ := And.intro i j
    exact ⟨c' • a + c • a', c * c', by simp [u, u'], by simp only [map_add, map_mul, map_smulₛₗ, e, e']; module⟩
  | smul y _ _ i =>
    obtain ⟨⟨a, c, u, e⟩, r, c', n, e'⟩ := And.intro i (h.surj y)
    exact ⟨r • a, c * c', by simp [u, h.unit.2 n], by simp only [map_mul, map_smulₛₗ, e, ← e']; module⟩
end

variable (U L H Ω) in
structure HeckeComplexFamily where
  cx : ∀ {R : Type} [CommRing R], (U →+* R) → ArtinAllFields.OperatorCalculus.Cx R
  op : ∀ {R : Type} [CommRing R] (g : U →+* R), Ω → (cx g ⟶ cx g)
  j : ℤ
  ops : L ⊕ H → Ω
  t : H → U

namespace HeckeComplexFamily
variable (C : HeckeComplexFamily U L H Ω)
section
variable (g : U →+* R) (e : Ω →₀ R) (val : Ω → R)
def Eigen : Prop := ∀ i X, val (X * C.ops (.inr i)) = g (C.t i) * val X ∧ val (C.ops (.inr i) * X) = g (C.t i) * val X
def Has : Prop := C.Eigen g val ∧ ∃ c : Vec (C.cx g) C.j, ∀ X, c.val (C.op g X) = val X
def HasProjectedEigenvector : Prop := C.Eigen g val ∧ ∃ c : Vec (C.cx g) C.j, c.IsProj (Finsupp.linearCombination R (C.op g) e) ∧ ∀ X, c.val (C.op g X) = val X
end
def Scal (X : Ω) : Prop := ∀ (R : Type) [CommRing R] (g : U →+* R), ∃ r : R, C.op g X = r • C.op g 1
def Comm (X : Ω) : Prop := ∀ (R : Type) [CommRing R] (g : U →+* R) i, Htpy (C.op g (X * C.ops (.inr i))) (C.op g (C.ops (.inr i) * X))

variable (P : Subring Ω) (w : U) (I : ℕ → Ideal U) (J 𝔭 : Ideal U) (g₀ : U →+* k) (val₀ : Ω → k) (g₁ : U →+* k₁) (v₁ : L → k₁) (g₂ : U →+* k₂) (v₂ : L → k₂)

structure Ok : Prop where
  hom : ∀ (R : Type) [CommRing R] (g : U →+* R), ∃ f : Ω →+* End (C.cx g), ⇑f = C.op g
  iso : ∀ (T R : Type) [CommRing T] [CommRing R] (g : U →+* T) (x : T →+* R), ∃ e : (tens x).cx.obj (C.cx g) ≅ C.cx (x.comp g),
    ∀ X, (tens x).cx.map (C.op g X) ≫ e.hom = e.hom ≫ C.op _ X
  fin : ∀ (R : Type) [CommRing R] (g : U →+* R), (∀ n : ℕ, n ≠ 0 → IsUnit (n : R)) → (∃ u, IsUnit u ∧ Sh.Perf u (C.cx g)) ∧ ∃ b, ∀ i > b, Subsingleton ((C.cx g).X i)
  ribbonData : IsRibbon w I J
  noeth : IsNoetherianRing (U ⧸ ⨅ m, I m)
  reg : RegAt J 𝔭
  at₀ : At J g₀
  zero : CharZero k₁
  ker₁ : ∀ r, g₁ r = 0 ↔ r ∈ 𝔭
  ker₂ : ∀ r ∈ J, g₂ r = 0
  mem : ∀ l, C.ops l ∈ P
  le : P ≤ .closure (Set.range C.ops ∪ {X | C.Scal X})
  comm : ∀ l, C.Comm (C.ops l)
  char : ∀ X l, val₀ (X * C.ops l) = val₀ X * val₀ (C.ops l)
  frac : ∀ l, ∃ a, ∃ c ∉ 𝔭, g₀ c * val₀ (C.ops (.inl l)) = g₀ a ∧ g₁ c * v₁ l = g₁ a ∧ g₂ c * v₂ l = g₂ a
  ex : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : U →+* R) m, At J g → I m ≤ RingHom.ker g →
    ∃ e val, C.HasProjectedEigenvector g e val ∧ (∀ X ∈ e.support, X ∈ P) ∧ Above g g₀ val₀ val
  simple : ∀ (R : Type) [CommRing R] [IsLocalRing R] [IsArtinianRing R] (g : U →+* R) val, At J g → ⨅ m, I m ≤ RingHom.ker g → IsNoetherianRing g.range → g w = 0 →
    C.Has g val → Above g g₀ val₀ val → I 1 ≤ RingHom.ker g
  alone : ∀ M : GeometricPointModule U L, M.Simple → ⨅ m, I m ≤ RingHom.ker M.g → M.g w = 0 → Sub (C.cx M.g) (fun l => C.op _ (C.ops l)) (Sum.elim M.ρ fun i => M.g (C.t i) • 1) →
    M.ker ≤ kerOf g₁ v₁ → kerOf g₂ v₂ ≤ M.ker

abbrev sys (φ : U →+* T) (op : Ω →+* End (C.cx φ)) (ϑ : L → T) : Sys T (L ⊕ H) H Ω := ⟨C.cx φ, C.j, op, C.ops, Sum.elim ϑ fun i => φ (C.t i), .inr⟩

variable {C P w I J 𝔭 g₀ val₀ g₁ v₁ g₂ v₂} (ok : C.Ok P w I J 𝔭 g₀ val₀ g₁ v₁ g₂ v₂)
section
variable {φ : U →+* T} {op : Ω →+* End (C.cx φ)} (eo : ⇑op = C.op φ) (ϑ : L → T) {x : T →+* R} {val : Ω → R}
include eo

theorem closure_le {s : Set Ω} (E : Subalgebra T (End (C.cx φ))) (h : ∀ X ∈ s, op X ∈ E) {X} (m : X ∈ Subring.closure (s ∪ {X | C.Scal X})) : op X ∈ E := by
  refine (Subring.closure_le (t := E.toSubring.comap op)).2 (Set.union_subset h fun X (k : C.Scal X) => ?_) m
  obtain ⟨r, e⟩ := k T φ
  rw [← eo, map_one] at e
  exact Set.mem_of_eq_of_mem (s := (E : Set (End (C.cx φ)))) e (E.smul_mem E.one_mem r)

include ok

theorem Ok.range {X} (m : X ∈ P) : op X ∈ (C.sys φ op ϑ).ρ.range := by
  refine closure_le eo (C.sys φ op ϑ).ρ.range ?_ (ok.le m)
  rintro _ ⟨l, rfl⟩; exact ⟨var l, evalAlgHom_var (fun l => op (C.ops l)) l⟩

theorem Ok.has : (C.sys φ op ϑ).Has x val → C.Has (x.comp φ) val := by
  rintro ⟨eg, c, rfl⟩
  obtain ⟨e, h⟩ := ok.iso T R φ x
  rw [← eo] at h
  obtain ⟨c', k⟩ := InductionComplexes.vec_iso c e
  exact ⟨eg, c', fun X => (k _ _ (h X)).1⟩

variable (x) in
theorem Ok.exists_map : ∃ (e : (tens x).cx.obj (C.cx φ) ≅ C.cx (x.comp φ)) (F : End (C.cx φ) →ₛₗ[x] (C.cx (x.comp φ) ⟶ C.cx (x.comp φ))),
    (∀ f : End (C.cx φ), (tens x).cx.map f ≫ e.hom = e.hom ≫ F f) ∧ ∀ X, F (op X) = C.op _ X := by
  obtain ⟨e, h⟩ := ok.iso T R φ x
  rw [← eo] at h
  let F : (C.cx φ ⟶ C.cx φ) →ₛₗ[x] (C.cx (x.comp φ) ⟶ C.cx (x.comp φ)) := ⟨⟨fun f => e.inv ≫ (tens x).cx.map f ≫ e.hom, by simp⟩, by simp [Coeff.coeffComplex_map_smul]⟩
  exact ⟨e, F, fun f => (e.hom_inv_id_assoc _).symm, fun X => (e.inv_comp_eq).2 (h X)⟩

theorem Ok.on_of : (C.sys φ op ϑ).HasProjectorEigenvector x val → ∃ e, C.HasProjectedEigenvector (x.comp φ) e val ∧ ∀ X ∈ e.support, X ∈ P := by
  rintro ⟨eg, c, ε, ⟨u, pj⟩, rfl⟩
  obtain ⟨e, F, h, eF⟩ := ok.exists_map eo x
  obtain ⟨c', k⟩ := InductionComplexes.vec_iso c e
  have : F ((C.sys φ op ϑ).ρ ε) ∈ Submodule.span R (C.op (x.comp φ) '' P) :=
    (Submodule.span_le (p := Submodule.comap F (Submodule.span R (C.op (x.comp φ) '' P))) (s := op '' P)).2
      (by rintro _ ⟨X, m, rfl⟩; exact Submodule.mem_comap.2 (Submodule.subset_span ⟨X, m, (eF X).symm⟩))
      (mem_span (op := op) (P := P) (pol_ind (P := (· ∈ (Algebra.adjoin T (op '' P)).comap (C.sys φ op ϑ).ρ)) (Subalgebra.smul_mem _ (one_mem _))
        (fun l => Algebra.subset_adjoin ⟨_, ok.mem l, (evalAlgHom_var (fun l => op (C.ops l)) l).symm⟩) (fun _ _ => add_mem) (fun _ _ => mul_mem) ε))
  obtain ⟨z, su, ez⟩ := (Finsupp.mem_span_image_iff_linearCombination R).1 (Submodule.smul_mem _ u this)
  exact ⟨z, ⟨eg, c', (k _ _ (by rw [ez, Linear.smul_comp, Linear.comp_smul, ← h])).2 pj, fun X => by rw [← eF]; exact (k _ _ (h _)).1⟩, fun _ m => su m⟩

theorem Ok.to_on {J : Ideal T} (ax : At J x) {z : Ω →₀ R} (su : ∀ X ∈ z.support, X ∈ P) : C.HasProjectedEigenvector (x.comp φ) z val → (C.sys φ op ϑ).HasProjectorEigenvector x val := by
  rintro ⟨eg, c, pj, ev⟩
  obtain ⟨e, F, h, eF⟩ := ok.exists_map eo x
  obtain ⟨c', k⟩ := InductionComplexes.vec_iso c e.symm
  replace h (f) : F f ≫ e.symm.hom = e.symm.hom ≫ (tens x).cx.map f := by rw [Iso.symm_hom, Iso.comp_inv_eq, Category.assoc, h, e.inv_hom_id_assoc]
  obtain ⟨ε, u, eu⟩ := ax.span (F.comp (C.sys φ op ϑ).ρ.toLinearMap) (v := Finsupp.linearCombination R (C.op _) z) (Submodule.sum_mem _ fun X m =>
    Submodule.smul_mem _ _ (Submodule.subset_span (let ⟨f, e⟩ := ok.range eo ϑ (su X m); ⟨f, (congrArg F e).trans (eF X)⟩)))
  exact ⟨eg, c', ε, ⟨u, (k _ _ (by rw [eu, Linear.smul_comp, Linear.comp_smul, ← h]; rfl)).2 pj⟩, funext fun X => by rw [← ev, ← eF]; exact (k _ _ (h _)).1.symm⟩

omit eo in
theorem Ok.alone' {K V : Type} [Field K] [IsAlgClosed K] [CharZero K] [AddCommGroup V] [Module K V] [Module.Finite K V] [Nontrivial V] (g : U →+* K)
    (ρ : L ⊕ H → Module.End K V) (s : Algebra.adjoin K (Set.range ρ) = ⊤) (le : ⨅ m, I m ≤ RingHom.ker g) (z : g w = 0) (hk : ∀ i, ρ (.inr i) = g (C.t i) • 1)
    (sub : Sub (C.cx g) (fun l => C.op _ (C.ops l)) ρ) : kerOf g (fun l => ρ (.inl l)) ≤ kerOf g₁ v₁ → kerOf g₂ v₂ ≤ kerOf g fun l => ρ (.inl l) := by
  have e : ρ = Sum.elim (fun l => ρ (.inl l)) fun i => g (C.t i) • 1 := funext (Sum.rec (fun _ => rfl) hk)
  have : Algebra.adjoin K (Set.range fun l => ρ (.inl l)) = ⊤ := by
    refine eq_top_mono (Algebra.adjoin_le ?_) s
    rintro _ ⟨l | i, rfl⟩
    · exact Algebra.subset_adjoin ⟨l, rfl⟩
    · rw [hk]; exact Subalgebra.smul_mem _ (one_mem _) _
  rw [e] at sub
  exact ok.alone { k := K, V := V, g := g, ρ := fun l => ρ (.inl l) } this le z sub

theorem Ok.exists_sys [IsLocalRing T] (γ : LocalRingUniversalProperty.IsGerm (⨅ m, I m) 𝔭 φ) : ∃ ϑ x₀, RingHom.comp x₀ φ = g₀ ∧ (C.sys φ op ϑ).Ok (J.map φ) (φ w) x₀ val₀ := by
  have := γ.prime
  have lJ : ⨅ m, I m ≤ J := (iInf_le _ 1).trans ok.ribbonData.one.le
  have aφ : At 𝔭 φ := ⟨γ.unit, γ.surj⟩
  have := γ.isPrime ok.ribbonData.prime lJ ok.reg.le
  obtain ⟨x₀, rfl⟩ := aφ.lift g₀ (fun r z => ok.at₀.zero.2 (sat_le ok.ribbonData.prime lJ ok.reg.le (γ.ker.1 z))) fun r n => ok.at₀.unit.2 fun m => n (ok.reg.le m)
  obtain ⟨x₁, rfl⟩ := aφ.lift g₁ (fun r z => (ok.ker₁ r).2 (sat_le γ.prime γ.le le_rfl (γ.ker.1 z))) fun r n => .mk0 _ (mt (ok.ker₁ r).1 n)
  have lo (t) (n : x₁ t ≠ 0) : IsUnit t := by
    obtain ⟨r, u, un, rfl⟩ := γ.assoc t
    exact un.mul (γ.unit.2 fun m => n (by rw [map_mul]; exact mul_eq_zero_of_right _ ((ok.ker₁ r).2 m)))
  have nat (n : ℕ) (z : n ≠ 0) : IsUnit (n : T) := lo _ (by have := ok.zero; simpa)
  choose a c nc e₀ e₁ e₂ using ok.frac
  choose ϑ eϑ using fun l => (γ.unit.2 (nc l)).dvd (a := φ (a l))
  have fr {R : Type} [CommRing R] {x : T →+* R} {l y} (e : x (φ (c l)) * y = x (φ (a l))) : y = x (ϑ l) :=
    ((γ.unit.2 (nc l)).map x).mul_left_cancel (by rw [e, eϑ, map_mul])
  have a₀ := (at_iff γ ok.ribbonData.prime lJ ok.reg.le).2 ok.at₀
  have on₀ : (C.sys φ op ϑ).HasProjectorEigenvector x₀ val₀ := by
    obtain ⟨z, val, h, su, ψ, e, ev⟩ := ok.ex k _ 1 ok.at₀ fun r m => ok.at₀.zero.2 (ok.ribbonData.one.le m)
    obtain rfl : val = val₀ := funext fun X => (residue k).injective ((ev X).trans (ok.at₀.ext e _).symm)
    exact ok.to_on eo ϑ a₀ su h
  have := (γ.quot lJ).regAt.1 ok.reg
  have : UniqueFactorizationMonoid (T ⧸ J.map φ) := by apply RegularLocalRings.ufd
  have kill {R : Type} [CommRing R] (x : T →+* R) : ⨅ m, I m ≤ RingHom.ker (x.comp φ) := fun r m => (congrArg x (γ.zero m)).trans x.map_zero
  refine ⟨ϑ, x₀, rfl, (ok.fin T φ nat).1, (ok.fin T φ nat).2, normal_of_ufd, a₀, nat, fun l => Sys.op_mem (by have := ok.comm l T φ; rwa [← eo] at this), on₀, ?_, ?_, ?_⟩
  · rintro X (l | i)
    exacts [(ok.char X _).trans (congrArg _ (fr (x := x₀) (e₀ l))), (on₀.1 i X).1.trans (mul_comm _ _)]
  · rintro R _ _ x val _ ax zw has ⟨ψ, e, ev⟩
    have := ok.noeth
    have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective (kill x))
    exact Ideal.map_le_iff_le_comap.2 (ok.ribbonData.one.ge.trans (ok.simple R _ val ((at_iff γ ok.ribbonData.prime lJ ok.reg.le).1 ax) (kill x)
      (isNoetherianRing_of_ringEquiv _ (x.comp φ).quotientKerEquivRange) zw (ok.has eo ϑ has) ⟨ψ, fun _ => e _, ev⟩))
  · intro M s zw (hk : ∀ i, M.ρ (.inr i) = M.g (φ (C.t i)) • 1) sub
    refine or_iff_not_imp_left.2 fun no => ?_
    obtain ⟨e, h⟩ := ok.iso T _ φ M.g
    rw [← eo] at h
    have : ∀ f, ev g₂ v₂ f = 0 → ev (M.g.comp φ) (fun l => M.ρ (.inl l)) f = 0 := by
      refine ok.alone' (M.g.comp φ) M.ρ s (kill _) zw hk ((TowerConstituents.sub_congr e fun l => h (C.ops l)).2 sub) fun f m => by_contra fun n => ?_
      rw [RingHom.mem_ker, ← ev_inl, RingHom.comp_apply] at m
      rw [RingHom.mem_ker, show v₁ = fun l => x₁ (ϑ l) from funext fun l => fr (e₁ l), ← ev_comp] at n
      refine no ⟨_, m, lo _ ?_⟩
      rw [evalAlgHom_apply₃, ← RingHom.comp_apply (ev _ _), ev_inl]
      exact n
    refine ⟨Ideal.map_le_iff_le_comap.2 fun r m => by simpa [ev_smul, ok.ker₂ r m] using this (r • 1), Sum.rec (fun l => ((γ.unit.2 (nc l)).map M.g).smul_left_cancel.1 ?_) hk⟩
    exact (rel_of this (e₂ l)).trans (by rw [RingHom.comp_apply, eϑ, map_mul, mul_smul]; rfl)
end

include ok in
theorem Ok.main (n : ℕ) : (∀ r ∈ I 1, ∃ u ∉ 𝔭, ∃ s, u * r - w * s ∈ I n) ∧ ∃ (R : Type) (_ : CommRing R) (g : U →+* R) (e val : _), C.HasProjectedEigenvector g e val ∧ (∀ X ∈ e.support, X ∈ P) ∧
    ∀ (R' : Type) [CommRing R'] [IsLocalRing R'] (g' : U →+* R'), (∀ r, residue R' (g' r) = 0 ↔ r ∈ J) → I n ≤ RingHom.ker g' → ∃ ψ : R →+* R', ψ.comp g = g' ∧
      (∀ X ∈ P, ∀ a c, g₀ c * val₀ X = g₀ a → residue R' (g' c) * residue R' (ψ (val X)) = residue R' (g' a)) ∧
      ∀ X ∈ Subring.closure ({X | C.Comm X} ∪ {X | C.Scal X}), ∃ a, ∃ c ∉ 𝔭, g' c * ψ (val X) = g' a := by
  obtain ⟨pr, -⟩ := ok.reg
  have prJ := ok.ribbonData.prime
  have := ok.noeth
  have lJ : ⨅ m, I m ≤ J := (iInf_le _ 1).trans ok.ribbonData.one.le
  obtain ⟨T, _, _, _, φ, aφ, kφ⟩ := exists_at (lJ.trans ok.reg.le)
  have γ : LocalRingUniversalProperty.IsGerm (⨅ m, I m) 𝔭 φ := ⟨pr, aφ.unit, aφ.surj, (kφ _).trans (mem_sat pr).symm⟩
  obtain ⟨op, eo⟩ := ok.hom T φ
  obtain ⟨ϑ, x₀, rfl, sys⟩ := ok.exists_sys eo γ
  have := γ.isPrime prJ lJ ok.reg.le
  obtain ⟨m, lt, H⟩ := sys.main n
  have := isNoetherianRing_of_surjective _ _ _ (Ideal.Quotient.factor_surjective (iInf_le I m))
  obtain ⟨R, _, _, _, g, ag, kg⟩ := exists_at (I := I m) ((ok.ribbonData.anti (by omega)).trans ok.ribbonData.one.le)
  replace kg (r) : g r = 0 ↔ r ∈ I m := (kg r).trans ⟨fun ⟨u, i, j⟩ => ok.ribbonData.cancel _ _ u i j, fun i => ⟨1, J.one_notMem, by simpa⟩⟩
  have d₁ {r} : g w ∣ g r ↔ r ∈ J := by rw [← ok.ribbonData.one, ← dvd_iff ok.ribbonData ag kg (by omega), pow_one]
  have wm (m) : w ^ m ∈ I m := by simpa [ok.ribbonData.zero] using ok.ribbonData.pow_mul m 0 1
  have zw : g w ^ m = 0 := by rw [← map_pow, kg]; exact wm m
  have := ag.artinian fun r i => let ⟨y, e⟩ := d₁.2 i; ⟨m, by rw [e, mul_pow, zw, zero_mul]⟩
  have can (i) (l : i < m) (y) (dv : g w ^ (i + 1) ∣ g w * y) : g w ^ i ∣ y := by
    obtain ⟨r, c, nc, e⟩ := ag.surj y
    rw [← (ag.unit.2 nc).dvd_mul_left, e, dvd_iff ok.ribbonData ag kg l.le, ← ok.ribbonData.mul, ← dvd_iff ok.ribbonData ag kg l, map_mul, ← e, mul_left_comm]
    exact dv.mul_left _
  obtain ⟨z, val, h, su, χ, eχ, ev⟩ := ok.ex R g m ag fun r => (kg r).2
  obtain ⟨x, rfl⟩ := aφ.lift g (fun r z => let ⟨u, i, j⟩ := (kφ r).1 z; (kg r).2 (ok.ribbonData.cancel _ _ u (fun m => i (ok.reg.le m)) (iInf_le I m j)))
    fun r i => ag.unit.2 fun m => i (ok.reg.le m)
  have ax := (at_iff γ prJ lJ ok.reg.le).2 ag
  obtain ⟨fl, val', h', th, rg⟩ := H (x := x) ⟨ax, fun {t} => by
    obtain ⟨r, u, un, rfl⟩ := γ.assoc t
    rw [Ideal.unit_mul_mem_iff_mem _ un, map_mul, (un.map x).dvd_mul_left, γ.mem_prime prJ lJ ok.reg.le]; exact d₁, zw, can⟩ (ok.to_on eo ϑ ax su h)
    ⟨χ, aφ.ext (x := (residue R).comp x) (y := χ.comp x₀) eχ, ev⟩
  obtain ⟨e, h', su'⟩ := ok.on_of eo ϑ h'
  refine ⟨fun r i => ?_, R, _, _, e, val', h', su', fun R' _ _ g' res le => ?_⟩
  · obtain ⟨t, dv⟩ := fl _ (Ideal.mem_map_of_mem φ (ok.ribbonData.one.le i))
    obtain ⟨s, u, nu, e⟩ := aφ.surj t
    exact ⟨u, nu, s, (dvd_iff ok.ribbonData ag kg lt.le).1 (dv.trans ⟨x (φ u), by simp [← e]; ring⟩)⟩
  obtain ⟨ψ, rfl⟩ := ag.lift g' (fun r z => le (ok.ribbonData.anti lt.le ((kg r).1 z))) fun r i => (residue_ne_zero_iff_isUnit _).1 (mt (res r).1 i)
  refine ⟨ψ, rfl, fun X mX a c e => ?_, fun X mX => ?_⟩
  · have : residue R (x.comp φ c * val' X - x.comp φ a) = 0 := by rw [map_sub, map_mul, eχ, eχ, th X (ok.range eo ϑ mX), ev, ← map_mul, e, sub_self]
    have := ((Ring.KrullDimLE.isNilpotent_iff_mem_maximalIdeal.2 ((residue_eq_zero_iff _).1 this)).map ((residue R').comp ψ)).eq_zero
    rwa [map_sub, map_mul, sub_eq_zero] at this
  · obtain ⟨t, dv⟩ := rg X (closure_le eo _ (fun X (i : C.Comm X) => Sys.op_mem (𝔖 := C.sys φ op ϑ) (by have := i T φ; rwa [← eo] at this)) mX)
    obtain ⟨s, u, nu, e⟩ := aφ.surj t
    have := map_dvd ψ dv
    rw [← map_pow, ← map_pow, show ψ (x (φ (w ^ n))) = 0 from le (wm n), zero_dvd_iff, map_sub, sub_eq_zero] at this
    exact ⟨s, u, nu, by simp [this, ← e]⟩

end ArtinAllFields.EF.RankInduction₂.Purity₃.FlatPurity.HeckeComplexFamily
