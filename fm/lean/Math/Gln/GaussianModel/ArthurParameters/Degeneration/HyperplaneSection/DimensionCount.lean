import Gln.GaussianModel.Ramanujan.Variety.Dimension.FibreDimension
import Gln.GaussianModel.Ramanujan.Variety.Dimension.Constructions
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.VarietyConstructions
import Gln.GaussianModel.Ramanujan.Cycles.Hypersurface.Universal

noncomputable section
namespace ArthurParameters.Cut.Hyper
open RamanujanBound Variety Module
variable {k σ : Type} [Field k] [Fintype σ] {N Q : Variety k}

def Along (y : N.Point) (F : σ → N.A) (a : σ → k) : Prop := ∃ u ∉ y.ideal, ∀ i, F i - a i • u ∈ y.ideal

namespace Along
variable {y : N.Point} {F : σ → N.A} {a : σ → k} (h : Along y F a)
include h

theorem sum_mem (G : σ → N.A) : ∑ i, F i * G i ∈ y.ideal ↔ ∑ i, a i • G i ∈ y.ideal := by
  obtain ⟨u, n, h⟩ := h
  have : ∑ i, F i * G i = ∑ i, (F i - a i • u) * G i + u * ∑ i, a i • G i := by simp [sub_mul, Finset.mul_sum]
  rw [this, y.ideal.add_mem_iff_right (_root_.sum_mem fun i _ => y.ideal.mul_mem_right _ (h i)), y.isPrime.mul_mem_iff_mem_or_mem, or_iff_right n]

theorem smul_mem (c : σ → k) : ∑ i, c i • F i ∈ y.ideal ↔ ∑ i, a i * c i = 0 := by
  have := h.sum_mem fun i => c i • 1
  simp only [mul_smul_comm, mul_one, smul_smul, ← Finset.sum_smul] at this
  exact this.trans ⟨fun m => by_contra fun n => y.ideal.one_notMem (((y.ideal.restrictScalars k).smul_mem_iff n).1 m), fun z => by simp [z]⟩

theorem comb {τ : Type} (c : τ → σ → k) : Along y (fun l => ∑ i, c l i • F i) fun l => ∑ i, c l i * a i := h.imp fun u h => ⟨h.1, fun l => by
  simpa only [smul_sub, Finset.sum_sub_distrib, smul_smul, ← Finset.sum_smul] using
    y.ideal.sum_mem (t := .univ) fun i _ => y.ideal.smul_of_tower_mem (c l i) (h.2 i)⟩

end Along

theorem mem_pt_of_injective (f : Map N Q) (i : Function.Injective f.deg) {y : N.Point} {a : Q.A} : a ∈ (f.pt y).ideal ↔ f.ring a ∈ y.ideal :=
  ⟨fun m => core_le (I := y.ideal.comap f.ring) m, fun m => Q.O.mem_of_proj_mem (S := (f.pt y).ideal) fun g => (f.mem_pt (Q.O.proj_mem ..)).2
    (Q.O.proj_comm N.O f.ring i (fun _ _ => f.map_mem) g a ▸ N.O.proj_mem_of_mem (S := y.ideal) m _)⟩

theorem critical_of_fields {A : Type} [CommRing A] [Algebra k A] [Algebra.FiniteType k A] {p : Ideal A} [p.IsPrime] (s : Algebra.IsSmoothAt k p) {a : A}
    (h : ∀ δ : Derivation k A A, δ a ∈ p) (D : Derivation k A p.ResidueField) : D a = 0 := by
  let L := Localization.AtPrime p
  have := Algebra.FiniteType.isNoetherianRing k A
  have := Module.finitePresentation_of_finite A Ω[A⁄k]
  let j := KaehlerDifferential.map k k A L
  let base := IsLocalizedModule.isBaseChange p.primeCompl L j
  obtain ⟨φ, e⟩ := Module.projective_lifting_property (Algebra.linearMap L p.ResidueField) (base.lift D.liftKaehlerDifferential) IsLocalRing.residue_surjective
  obtain ⟨ψ, u, e'⟩ := Module.FinitePresentation.exists_lift_of_isLocalizedModule p.primeCompl (Algebra.linearMap A L) (φ.restrictScalars A ∘ₗ j)
  have one : algebraMap L p.ResidueField (φ (j (.D k A a))) = D a := (LinearMap.congr_fun e _).trans ((base.lift_eq _ _).trans (by simp))
  have two : algebraMap A L (ψ (.D k A a)) = u.1 • φ (j (.D k A a)) := LinearMap.congr_fun e' _
  have z : algebraMap A p.ResidueField (ψ (.D k A a)) = 0 := Ideal.algebraMap_residueField_eq_zero.2 (h (ψ.compDer (KaehlerDifferential.D k A)))
  rw [IsScalarTower.algebraMap_apply A L, two, Algebra.smul_def, map_mul, one, ← IsScalarTower.algebraMap_apply] at z
  exact (mul_eq_zero.1 z).resolve_left (Ideal.algebraMap_residueField_eq_zero.not.2 u.2)

variable [IsAlgClosed k]

theorem exists_along {p : (space k σ).Point} (max : IsMax p) : ∃ a : σ → k, a ≠ 0 ∧
    ∀ {N : Variety k} (f : Map N (space k σ)) [f.Linear] {y : N.Point}, f.pt y = p → Along y (fun i => f.ring ((System.coordinates k σ).val i)) a := by
  let S := System.coordinates k σ
  obtain ⟨j, n⟩ := S.exists_val_notMem p
  choose a h using fun i => Point.exists_ratio max (S.mem i) (S.mem j) n
  refine ⟨a, fun z => n (by simpa only [z, Pi.zero_apply, zero_smul, sub_zero] using h j), ?_⟩
  rintro N f _ y rfl
  exact ⟨_, (f.mem_pt (S.mem j)).not.1 n, fun i => by simpa only [map_sub, map_smul] using! show f.alg (S.val i - a i • S.val j) ∈ y.ideal from core_le (I := y.ideal.comap f.ring) (h i)⟩

theorem exists_along_system (S : N.System σ) {p : (space k σ).Point} (max : IsMax p) : ∃ a : σ → k, a ≠ 0 ∧ ∀ {y : N.Point}, S.map.pt y = p → Along y S.val a :=
  (exists_along max).imp fun _ h => ⟨h.1, fun e => (funext (MvPolynomial.aeval_X (R := k) S.val)) ▸ h.2 S.map e⟩

variable [N.Projective] [Q.Projective]

theorem exists_nowhere (f : Map N Q) [f.Linear] {ι : Type} (F : ι → σ → N.A)
    (h : ∀ w, ∃ y, w ≤ y ∧ IsMax y ∧ ∃ E : Submodule k (σ → k), finrank k E + (f.pt w).dim < Fintype.card σ ∧
      ∀ x, IsMax x → f.pt x = f.pt y → ∀ e : σ → k, (∀ j, ∑ i, e i • F j i ∈ x.ideal) → e ∈ E) :
    ∃ e : σ → k, ∀ y : N.Point, ∃ j, ∑ i, e i • F j i ∉ y.ideal := by
  classical
  by_contra! all
  have : Nonempty σ := let ⟨y, _⟩ := all 0; let ⟨_, _, _, _, l, _⟩ := h y; Fintype.card_pos_iff.1 (by omega)
  let P := space k σ
  let S := System.coordinates k σ
  let I := (N.prod P).zeros (.span (.range fun j => ∑ i, (N.snd P).ring (S.val i) * (N.fst P).ring (F j i)))
  have mem {z e} (a : Along z (fun i => (N.snd P).ring (S.val i)) e) : z ∈ I ↔ ∀ j, ∑ i, (e i : k) • F j i ∈ ((N.fst P).pt z).ideal :=
    Ideal.span_le.trans <| Set.range_subset_iff.trans <| forall_congr' fun j => (a.sum_mem _).trans <| by
      simp only [mem_pt_of_injective (N.fst P) fun _ _ => congrArg Prod.fst, ← Map.alg_apply, map_sum, map_smul]
  obtain ⟨w, hw, gen⟩ : P.generic ∈ (N.snd P).pt '' I := by_contra fun n => by
    obtain ⟨p, -, max, n⟩ := Point.exists_isMax_mem ((N.snd P).isClosedMap _ (isClosed_zeros _)).isOpen_compl n
    obtain ⟨e, -, a⟩ := exists_along max
    obtain ⟨y, bad⟩ := all e
    obtain ⟨z, rfl, q⟩ := exists_pt_prod N P y p
    exact n ⟨z, (mem (a _ q)).2 bad, q⟩
  obtain ⟨y, l, max, E, dim, forced⟩ := h ((N.fst P).pt w)
  obtain ⟨z, l₁, rfl⟩ := (N.fst P).exists_ge l
  let g := (f.comp (N.fst P)).pair (N.snd P)
  have g₁ z : (Q.fst P).pt (g.pt z) = f.pt ((N.fst P).pt z) := by rw [← Map.pt_comp, Map.fst_pair, Map.pt_comp]
  have g₂ z : (Q.snd P).pt (g.pt z) = (N.snd P).pt z := by rw [← Map.pt_comp, Map.snd_pair]
  obtain ⟨v, l₂, -, same, big⟩ := (Q.fst P).exists_fibre_le (g.pt_mono l₁)
  obtain ⟨v, l₃, rfl⟩ := g.exists_ge l₂
  have small := dim_le_pt_prod Q P (g.pt v)
  have top := (Q.snd P).dim_pt_le (g.pt w)
  simp only [g₁, g₂] at same big small top
  rw [gen, dim_generic, dim_space] at top
  rw [same] at small
  obtain ⟨r, left⟩ := E.subtype.exists_leftInverse_of_injective E.ker_subtype
  let L := (finBasis k E).equivFun.toLinearMap ∘ₗ r
  obtain ⟨p, l₄, zero, -⟩ := Point.exists_zero_of_ample (x := (N.snd P).pt v)
    (fun j => ⟨S.deg, ∑ i, L (fun l => if i = l then 1 else 0) j • S.val i, sum_mem fun i _ => Submodule.smul_mem _ _ (S.mem i)⟩)
    (fun _ => (ordinary_space k σ).polarises.ample) (by rw [Fintype.card_fin]; omega)
  obtain ⟨x, l', rfl⟩ := (N.snd P).exists_ge l₄
  obtain ⟨u, l'', max'⟩ := x.exists_isMax
  obtain ⟨e, ne, a⟩ := exists_along ((N.snd P).isMax_pt max')
  have m := forced _ ((N.fst P).isMax_pt max') ((f.isMax_pt max).eq_of_ge (same ▸ f.pt_mono ((N.fst P).pt_mono (l'.trans l'')))) e
    ((mem (a _ rfl)).1 (mem_zeros_of_le hw (l₃.trans (l'.trans l''))))
  have z : L e = 0 := funext fun j => by
    simpa [L.pi_apply_eq_sum_univ e] using ((a (.id _) (Map.pt_id _)).smul_mem _).1 ((N.snd P).pt_mono l'' (zero j))
  exact ne (congrArg Subtype.val ((LinearMap.congr_fun left ⟨e, m⟩).symm.trans ((finBasis k E).equivFun.map_eq_zero_iff.1 z)))

end ArthurParameters.Cut.Hyper
