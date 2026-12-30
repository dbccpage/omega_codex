import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Terms
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.CechComplexes.Projector
noncomputable section
namespace ArtinSoluble.R.Glue
open Function Bundle ArtinSoluble.Cech
variable {R S P G M M' : Type} [CommRing R] [CommRing S] [Algebra R S] [Group G] {u : R} {f : Fin 5 → R}
  [AddCommGroup M] [Module R M] [Module S M] [IsScalarTower R S M]
  [AddCommGroup M'] [Module R M'] [Module S M'] [IsScalarTower R S M']
  {a b : Datum P G u f} {I J : Face} {B : Subgroup G} {v : S}

theorem exists_isFn {ι : Type} {N : Subgroup G} {Q : Finset ι} (φ : M →ₗ[S] M') {x : ι → G → M'} (hx : IsFn N Q x)
    (h : ∀ i g, ∃ y, φ y = x i g) : ∃ w, IsFn N Q w ∧ push φ w = x := by
  refine ⟨push (fun y => invFun φ y - invFun φ 0) x, hx.push (sub_self _), funext₂ fun i g => ?_⟩
  simp [invFun_eq (h i g), invFun_eq (f := φ) ⟨0, map_zero φ⟩]

theorem secMap_one (h : a ≤ b) (k : I ≤ J) (φ : M →ₗ[S] M') (hM) (e : a.faceIndexUnion I = b.faceIndexUnion J) (x) :
    (secMap h k 1 φ hM x).1 = push φ x.1 := by rw [secMap_same _ _ _ _ _ e]; ext; simp

theorem fnMap_one (h : a ≤ b) (k : I ≤ J) (φ : M →ₗ[S] M') (x) : (fnMap h k 1 φ x).1 = push φ x.1 := by ext; simp

variable (hM : CLives u M (mon f I))

theorem secMap_act (g : G) (x) : (secMap (le_refl a) le_rfl g (.id (R := S)) hM x).1 = act g x.1 :=
  secMap_same _ _ _ _ _ rfl x

theorem ind_piece [a.N.Normal] (le : a.N ≤ B) (sp : a.W.SplitOn B a.N (a.faceIndexUnion I) (mon f I)) (h : Nice v M) :
    ∀ n, Ind v (a.N.subgroupOf B) fun g => (pieceMap (le_refl a) le_rfl g.1 (.id (R := S)) hM).f n
  | 0 | _ + 3 => Ind.unit _
  | 2 => ind_fn h B a.N le _ _ fun _ _ => rfl
  | 1 => by
    obtain ⟨π, mem, fix, eq, -⟩ := sp.exists_complete_equivariant_projector S hM
    exact (ind_fn h B a.N le ((a.faceIndexUnion I).disjSum (a.faceIndexUnion I))
      (fun g => (rep S _ G M g.1).restrict fun _ hx => IsFn.act hx g.1) fun _ _ => rfl).retract
      (K := a.W.completeSections S a.N (a.faceIndexUnion I) M) (Submodule.inclusion fun _ hx => IsAdicSection.isFn hx) (π.restrict fun x _ => mem x)
      (fun x => Subtype.ext (fix _ x.2)) (fun g x => Subtype.ext (secMap_act hM g.1 x))
      fun g x => Subtype.ext ((eq _ x.2 g g.2).trans (secMap_act (S := S) hM g.1 ⟨_, mem _⟩).symm)

theorem desc_piece [b.N.Normal] (h : b ≤ a) (eW : b.W = a.W) (e : b.faceIndexUnion I = a.faceIndexUnion I)
    (sp : a.W.SplitOn b.N a.N (a.faceIndexUnion I) (mon f I)) :
    ∀ n, Desc (fun g : b.N => (pieceMap (le_refl a) le_rfl g.1 (.id (R := S)) hM).f n) ((pieceMap h le_rfl 1 .id hM).f n)
  | 0 | _ + 3 => ⟨fun _ _ _ => rfl, fun _ _ => ⟨0, rfl⟩⟩
  | 2 => by
    have k := fnMap_one h (le_refl I) (.id : M →ₗ[S] M)
    refine ⟨fun x y E => Subtype.ext ((k x).symm.trans ((congrArg Subtype.val E).trans (k y))),
      fun x hx => ⟨⟨x.1, ?_⟩, Subtype.ext (k _)⟩⟩
    rw [e]; exact IsFn.of_act_eq x.2 fun g hg => congrArg Subtype.val (hx ⟨g, hg⟩)
  | 1 => by
    have k := secMap_one h (le_refl I) (.id : M →ₗ[S] M) hM e
    refine ⟨fun x y E => Subtype.ext ((k x).symm.trans ((congrArg Subtype.val E).trans (k y))),
      fun x hx => ⟨⟨x.1, ?_⟩, Subtype.ext (k _)⟩⟩
    have : IsFn b.N _ x.1 := (IsAdicSection.isFn x.2).of_act_eq fun g hg =>
      (secMap_act hM g x).symm.trans (congrArg Subtype.val (hx ⟨g, hg⟩))
    rw [e, eW]
    exact ⟨this, fun m => sp.mem_of_isFn (hM.quot m) h.N le_rfl (IsAdicSection.mem x.2 m) (this.push rfl)⟩

theorem split_piece (h : a ≤ b) (eN : a.N = b.N) (e : a.faceIndexUnion I = b.faceIndexUnion I)
    (sp : a.W.SplitOn B a.N (a.faceIndexUnion I) (mon f I)) : ∀ n, ∃ r : (two (b.s I S M)).X n →ₗ[S] (two (a.s I S M)).X n,
      (∀ x, r ((pieceMap h le_rfl 1 .id hM).f n x) = x) ∧
      ∀ g ∈ B, ∀ x, r ((pieceMap le_rfl le_rfl g .id hM).f n x) = (pieceMap le_rfl le_rfl g .id hM).f n (r x)
  | 0 | _ + 3 => ⟨0, fun _ => rfl, fun _ _ _ => rfl⟩
  | 2 => ⟨Submodule.inclusion (by rw [eN, e]), fun x => Subtype.ext (fnMap_one h le_rfl .id x), fun _ _ _ => rfl⟩
  | 1 => by
    obtain ⟨π, mem, fix, eq, -⟩ := sp.exists_complete_equivariant_projector S hM
    exact ⟨π.restrict fun x _ => mem x, fun x => Subtype.ext ((congrArg π (secMap_one h le_rfl .id hM e x)).trans (fix _ x.2)),
      fun g hg x => Subtype.ext (((congrArg π (secMap_act hM g x)).trans (eq x.1 (by rw [eN, e]; exact IsAdicSection.isFn x.2) g hg)).trans
        (secMap_act (S := S) hM g ⟨_, mem _⟩).symm)⟩

include hM in
theorem red_piece (hM' : CLives u M' (mon f I)) {φ : M →ₗ[S] M'} {m : ℕ} (h : Red v φ) (hv : v = algebraMap R S (u ^ m)) :
    ∀ n, Red v ((pieceMap (le_refl a) le_rfl 1 φ hM').f n)
  | 0 | _ + 3 => .mk' (fun _ => ⟨0, rfl⟩) (fun _ => rfl) fun _ _ => ⟨0, rfl⟩
  | 2 => by
    have k := fnMap_one (le_refl a) (le_refl I) φ
    refine .mk' (fun y => ?_) (fun _ => Subtype.ext (funext₂ fun _ _ => h.kill _)) fun x hx => ?_
    · obtain ⟨w, hw, e⟩ := exists_isFn φ y.2 fun _ _ => h.surj _
      exact ⟨⟨w, hw⟩, Subtype.ext ((k _).trans e)⟩
    · obtain ⟨w, hw, e⟩ := exists_isFn (LinearMap.lsmul S M v) x.2 fun i g =>
        (h.ker _).1 (congrFun₂ ((k x).symm.trans (congrArg Subtype.val hx)) i g)
      exact ⟨⟨w, hw⟩, Subtype.ext e⟩
  | 1 => by
    have k := secMap_one (le_refl a) (le_refl I) φ hM' rfl
    obtain ⟨π, mem, fix, -, red⟩ := (enlargeOn (le_refl a) le_rfl (le_refl I)).split.exists_complete_equivariant_projector S hM
    refine .mk' (fun y => ?_) (fun _ => Subtype.ext (funext₂ fun _ _ => h.kill _)) fun x hx => ?_
    · obtain ⟨w, hw, e⟩ := exists_isFn φ (IsAdicSection.isFn y.2) fun _ _ => h.surj _
      let ψ := (Submodule.quotEquivOfEq (Ideal.span {u} ^ m • ⊤) (LinearMap.ker (φ.restrictScalars R))
        (Submodule.ext fun x => mem_pow_smul.trans (Iff.trans (by simp only [hv, algebraMap_smul]) (h.ker x).symm))).trans
        ((φ.restrictScalars R).quotKerEquivOfSurjective h.surj)
      refine ⟨⟨π w, mem w⟩, Subtype.ext ((k _).trans (Eq.trans (congrArg (push ψ) (red m w ?_)) e))⟩
      convert IsAdicSection.mem_push y.2 ψ.symm.toLinearMap modPow_kill using 1
      rw [← e]; exact funext₂ fun i g => (ψ.symm_apply_apply _).symm
    · obtain ⟨w, hw, e : v • w = _⟩ := exists_isFn (LinearMap.lsmul S M v) (IsAdicSection.isFn x.2) fun i g =>
        (h.ker _).1 (congrFun₂ ((k x).symm.trans (congrArg Subtype.val hx)) i g)
      exact ⟨⟨π w, mem w⟩, Subtype.ext (show v • π w = _ by rw [← map_smul, e]; exact fix _ x.2)⟩

theorem quasiIso_pieceMap (h : a ≤ b) (k : J ≤ I) (eW : a.W = b.W) (eN : a.N = b.N)
    (onto : ∀ φ : P → G → M, IsFn a.N (b.faceIndexUnion I) φ →
      ∃ w, a.W.IsAdicSection a.N (b.faceIndexUnion I) w ∧ ∀ q ∉ a.faceIndexUnion J, ∀ g, w (.inl q) g = φ q g) :
    IsQuasiIsoAfterInverting ⊥ (pieceMap h k 1 (.id (R := S)) hM) := by
  refine isQuasiIsoAfterInverting_twoMap _ (fun x _ hx => ⟨1, one_mem _, ?_⟩) (fun y z e => ⟨1, one_mem _, ?_⟩) fun y => ⟨1, one_mem _, ?_⟩
  all_goals simp only [one_smul]
  · have A := secMap_agree h k 1 .id hM x
    rw [hx] at A
    ext (q | q) g
    · simpa using (A.inl q g).symm
    · by_cases hq : q ∈ a.faceIndexUnion J
      · simpa using (A.inr q hq g).symm
      · exact (IsAdicSection.isFn x.2).supp _ (by simpa) g
  · have hy : a.W.IsAdicSection a.N (b.faceIndexUnion I) y.1 := by rw [eW, eN]; exact y.2
    replace e q g : y.1 (.inl q) g = z.1 q g := by simpa using congrArg (·.1 q g) e
    have off q (hq : q ∉ a.faceIndexUnion J) g : y.1 (.inl q) g = 0 := (e q g).trans (IsFn.supp z.2 q hq g)
    have cl q g : cut ((a.faceIndexUnion J).disjSum (a.faceIndexUnion J)) y.1 (.inl q) g = y.1 (.inl q) g := by
      by_cases hq : q ∈ a.faceIndexUnion J <;> simp [cut, hq, off]
    refine ⟨⟨cut _ y.1, hy.isFn.cut, fun m => ?_⟩, Subtype.ext (secMap_eq h k 1 .id hM _ hy ⟨?_, ?_⟩),
      Subtype.ext (funext₂ fun q g => (cl q g).trans (e q g))⟩
    · rw [← cut_push rfl]
      exact (enlargeOn le_rfl h k).mem_cut (hM.quot m) (hy.mem m) fun q hq g => congrArg (modPow u M m) (off q hq g)
    · simp [cl]
    · simp +contextual [cut]
  · obtain ⟨w, hw, e⟩ := onto y.1 (by rw [eN]; exact y.2)
    refine ⟨⟨w, hw.mono h.W h.N⟩, ⟨y.1 - w ∘ Sum.inl, fun q hq g => by simp [e q hq],
      (IsFn.sub (by rw [eN]; exact y.2) hw.isFn.inl).inv⟩, Subtype.ext (funext₂ fun q g => ?_)⟩
    change w _ g + (y.1 q (1⁻¹ * g) - w _ (1⁻¹ * g)) = _
    simp

include hM in
theorem onto_piece (h : a ≤ b) (k : J ≤ I) (nice : Nice (algebraMap R S u) M) (φ : P → G → M) (hφ : IsFn a.N (b.faceIndexUnion I) φ) :
    ∃ w, a.W.IsAdicSection a.N (b.faceIndexUnion I) w ∧ ∀ q ∉ a.faceIndexUnion J, ∀ g, w (.inl q) g = φ q g := by
  classical
  obtain ⟨π, mem, -, -, red⟩ := (enlargeOn h le_rfl (le_refl I)).split.exists_complete_equivariant_projector S hM
  obtain ⟨w, hw⟩ := Nice.approx (.pi fun _ => .pi fun _ => nice) (.pi fun _ => .pi fun _ => nice)
    (LinearMap.funLeft S (G → M) (fun q : {q // q ∉ a.faceIndexUnion J} => Sum.inl q.1) ∘ₗ π)
    ((· ∘ Subtype.val) '' {φ | IsFn a.N (b.faceIndexUnion I) φ}) (by
      rintro _ ⟨φ, hφ : IsFn _ _ _, rfl⟩
      obtain ⟨w, hw, e⟩ := (enlargeOn le_rfl h k).exists_s (hM.quot 1) (hφ.push (map_zero (modPow u M 1)))
      obtain ⟨w, -, rfl⟩ := exists_isFn (modPow u M 1) hw.isFn fun _ _ => Submodule.mkQ_surjective _ _
      have d := hφ.sub (mem w).isFn.inl
      obtain ⟨ψ, hψ, e⟩ := exists_isFn (LinearMap.lsmul R M (u ^ 1))
        (d.sub ((d.cut (Q := a.faceIndexUnion J)).mono le_rfl (probes_subset_of_le h k))) fun q g => modPow_eq_zero.1 (by
          by_cases hq : q ∈ a.faceIndexUnion J
          · simp [cut, hq]
          · have := (congrFun₂ (red 1 w hw) (.inl q) g).trans (e q hq g)
            simp only [Pi.sub_apply, cut_of_notMem hq, sub_zero, map_sub, sub_eq_zero]; exact this.symm)
      refine ⟨w, _, ⟨ψ, hψ, rfl⟩, funext₂ fun q g => ?_⟩
      have : u • ψ q g = φ q g - π w (.inl q) g := by simpa [cut, q.2] using congrFun₂ e q g
      simp [this]) ⟨φ, hφ, rfl⟩
  exact ⟨π w, mem w, fun q hq g => congrFun₂ hw ⟨q, hq⟩ g⟩

end ArtinSoluble.R.Glue
