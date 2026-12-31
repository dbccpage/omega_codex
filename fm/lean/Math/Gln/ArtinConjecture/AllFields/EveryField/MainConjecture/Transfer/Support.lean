import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Ring
import Gln.ForMathlib.Compatibility.MemLp
noncomputable section
namespace ArtinAllFields.EF.MC.Tr
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa
variable {p : ℕ} [Fact p.Prime] {A G H : Type} [CommRing A] [PComplete p A] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G]
  [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] {N : Subgroup G} {θ : Iwasawa A G}

def incl (N : Subgroup G) : N →ₜ* G := ⟨N.subtype, continuous_subtype_val⟩

theorem coeff_push (φ : G →ₜ* H) (U : OpenSubgroup G) (V : OpenSubgroup H) (h : ∀ g ∈ U, φ g ∈ V) (θ : Iwasawa A G) :
    (proj V (push A φ θ)).coeff = (proj U θ).coeff.mapDomain (QuotientGroup.map U.toSubgroup V.toSubgroup φ.toMonoidHom h) := by
  rw [proj_push φ U V h]; rfl

theorem supp_push {s : Set G} {t : Set H} (h : Supp s θ) (φ : G →ₜ* H) (l : ∀ g ∈ s, φ g ∈ t) : Supp t (push A φ θ) := fun V q n => by
  classical
  rw [coeff_push φ _ V (mem_of_mem_comap φ V)] at n
  obtain ⟨q, m, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (Finsupp.mem_support_iff.2 n))
  obtain ⟨g, k, rfl⟩ := h _ q (Finsupp.mem_support_iff.1 m)
  exact ⟨_, l g k, rfl⟩

theorem push_congr {s : Set G} (h : Supp s θ) {φ ψ : G →ₜ* H} (e : ∀ g ∈ s, φ g = ψ g) : push A φ θ = push A ψ θ := by
  refine Iwasawa.ext fun V => MonoidAlgebra.coeff_injective ?_
  let U := V.comap φ.toMonoidHom φ.continuous ⊓ V.comap ψ.toMonoidHom ψ.continuous
  rw [coeff_push φ U V fun _ m => m.1, coeff_push ψ U V fun _ m => m.2]
  refine Finsupp.mapDomain_congr fun q m => ?_
  obtain ⟨g, k, rfl⟩ := h _ q (Finsupp.mem_support_iff.1 m)
  exact congrArg QuotientGroup.mk (e g k)

theorem supp_of_push (h : ∀ (H : Type) [CommGroup H] [TopologicalSpace H] [IsFiniteZpModule p H] (φ ψ : G →ₜ* H), (∀ g ∈ N, φ g = ψ g) → push A φ θ = push A ψ θ) :
    Supp N θ := fun U q n => by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  let W := N ⊔ U.toSubgroup
  suffices g ∈ W by
    obtain ⟨a, m, b, k, rfl⟩ := Subgroup.mem_sup.1 this
    exact ⟨a, m, (QuotientGroup.mk_mul_of_mem a k).symm⟩
  have o : IsOpen (W : Set G) := Subgroup.isOpen_mono le_sup_right U.isOpen
  have := W.isClosed_of_isOpen o
  have := QuotientGroup.discreteTopology o
  let φ : G →ₜ* G × G ⧸ W := .prod (.id G) ⟨QuotientGroup.mk' W, continuous_quot_mk⟩
  let V : OpenSubgroup (G × G ⧸ W) := U.prod ⟨⊥, isOpen_discrete _⟩
  have e := coeff_push φ U V (fun g m => ⟨m, (QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sup_right m)⟩) θ
  rw [h _ φ (.inl _ _) fun g m => Prod.ext rfl ((QuotientGroup.eq_one_iff g).2 (Subgroup.mem_sup_left m)), 
    coeff_push (ContinuousMonoidHom.inl G (G ⧸ W)) U V fun _ m => ⟨m, rfl⟩] at e
  have key {α β : Type} {u v : α → β} {x : α →₀ A} {a} (e : x.mapDomain u = x.mapDomain v) (n : x a ≠ 0) (i : Function.Injective v) : v a ∈ Set.range u :=
    Finsupp.mem_range_of_mapDomain_ne_zero (x := x) (by rwa [e, Finsupp.mapDomain_apply_of_injective i])
  obtain ⟨⟨a⟩, k⟩ := key e n (by rintro ⟨a⟩ ⟨b⟩ k; exact QuotientGroup.eq.2 (QuotientGroup.eq.1 k).1)
  have : (1 : G ⧸ W)⁻¹ * g = 1 := (QuotientGroup.eq.1 k).2
  simpa using this

theorem supp_iff [IsFiniteZpModule p N] : Supp N θ ↔ ∃ b, push A (incl N) b = θ := by
  rw [← supp_range_iff, show Set.range (incl N) = N from Subtype.range_coe]

theorem exists_retraction (cl : IsClosed (N : Set G)) (sat : ∀ g, g ^ p ∈ N → g ∈ N) : ∃ ρ : G →ₜ* N, ∀ g : N, ρ g = g := by
  obtain ⟨n, q, s, qs, tor⟩ := IsFiniteZpModule.exists_torus (p := p) (G := G ⧸ N)
  let π : G →ₜ* _ := q.comp ⟨QuotientGroup.mk' N, continuous_quot_mk⟩
  have ker (g) : π g = 1 ↔ g ∈ N := by
    refine ⟨fun e => ?_, fun m => (congrArg q ((QuotientGroup.eq_one_iff g).2 m)).trans (map_one q)⟩
    obtain ⟨k, e⟩ := IsFiniteZpModule.exists_pow_eq_one ((tor g).2 e)
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at e
    induction k with
    | zero => simpa using e
    | succ k ih => exact ih (sat _ (by rwa [← pow_mul]))
  obtain ⟨f, hf⟩ := IsFiniteZpModule.exists_lift (p := p) fun i : Fin n => (s (.ofAdd (Pi.single i 1))).out
  have h : π.comp f = .id _ := IsFiniteZpModule.pi_ext fun i => show q (f _) = _ by rw [hf, QuotientGroup.out_eq', qs]; rfl
  replace h (x) : π (f x) = x := DFunLike.congr_fun h x
  refine ⟨⟨.mk' (fun g => ⟨g / f (π g), (ker _).1 (by simp [h])⟩) fun a b => Subtype.ext (by simp [mul_div_mul_comm]),
    (continuous_id.div' (f.continuous.comp π.continuous)).subtype_mk _⟩, fun g => Subtype.ext ?_⟩
  change g.1 / f (π g) = g
  simp [(ker g).2 g.2]

theorem exists_form [IsCNL A] [IsFiniteZpModule p N] (ρ : G →ₜ* N) (hρ : ∀ g : N, ρ g = g) (γ : G →ₜ* H) (hγ : ∀ g ∈ N, γ g = 1) (prim : IsPrimitive (push A γ θ)) :
    ∃ l : Iwasawa A G →+ Iwasawa A G, IsUnit (l θ) ∧ (∀ x, Supp N (l x)) ∧ (∀ b, Supp (N : Set G) b → ∀ x, l (b * x) = b * l x) ∧
      ∀ (B : Type) [CommRing B] [PComplete p B] (f : B →+* A) x, ∃ y, l (mapCoeff G f x) = mapCoeff G f y := by
  obtain ⟨U, q, u⟩ : ∃ U q, IsUnit ((proj U (push A γ θ)).coeff q) := by
    by_contra! h
    refine prim ⟨1, Iwasawa.ext fun U => MonoidAlgebra.coeff_injective (Finsupp.ext fun q => ?_)⟩
    rw [pow_one, coeff_proj_mapCoeff, (residue_eq_zero_iff _).2 (h U q)]; simp
  obtain ⟨l, e⟩ : ∃ l : Iwasawa A G →+ Iwasawa A G, ∀ x, l x = push A (incl N) ((proj U (prodEquiv A N H (push A (ρ.prod γ) x))).coeff q) :=
    ⟨.mk' (fun x => push A (incl N) ((proj U (prodEquiv A N H (push A (ρ.prod γ) x))).coeff q)) (by simp), fun _ => rfl⟩
  refine ⟨l, ?_, fun x => supp_iff.2 ⟨_, (e x).symm⟩, fun b s x => ?_, fun B _ _ f x => ?_⟩
  · have : (push A γ).toRingHom = (mapCoeff H (aug A N).toRingHom).comp ((prodEquiv A N H).toAlgHom.comp (push A (ρ.prod γ))).toRingHom :=
      ringHom_ext' (maximalIdeal _) (by simpa [Iwasawa.isUnit_iff] using PComplete.mem_maximalIdeal p A) (by simp [Iwasawa.isUnit_iff]) 
        (by simp [IsScalarTower.algebraMap_apply A (Iwasawa A N) (Iwasawa (Iwasawa A N) H)]) (by simp)
    rw [show push A γ θ = _ from RingHom.congr_fun this θ, RingHom.comp_apply, coeff_proj_mapCoeff] at u
    rw [e, Iwasawa.isUnit_iff, aug_push]; exact u
  · obtain ⟨b, rfl⟩ := supp_iff.1 s
    have : (ρ.prod γ).comp (incl N) = .inl _ _ := ContinuousMonoidHom.ext fun g => Prod.ext (hρ g) (hγ g g.2)
    simp only [e, map_mul, push_push, this, prodEquiv_push_inl, ← coeff_proj_algebraMap_mul]
    rw [← map_mul, coeff_proj_algebraMap_mul, map_mul]
  · rw [e, push_mapCoeff, prodEquiv_mapCoeff, coeff_proj_mapCoeff, push_mapCoeff]; exact ⟨_, rfl⟩

theorem exists_lift {S M M' : Type} [CommRing S] [AddCommGroup M] [Module S M] [AddCommGroup M'] [Module S M'] (I : Ideal S) [IsPrecomplete I M] [h : IsHausdorff I M']
    (f g : M →ₗ[S] M') (k : ∀ x, ∃ a b, x - a ∈ I • (⊤ : Submodule S M) ∧ g a = f b) (x) : ∃ y, f y = g x := by
  let c := (f.coprod g).rangeRestrict
  have : IsHausdorff I (f.coprod g).range := ⟨fun x m => Subtype.ext (h.haus x fun n =>
    SModEq.zero.2 (Submodule.smul_top_le_comap_smul_top _ (Submodule.subtype _) (SModEq.zero.1 (m n))))⟩
  refine (surjective_of_mkQ_comp_surjective (I := I) (f := c ∘ₗ .inl _ _ _) ?_ (c (0, x))).imp fun y e => by simpa [c] using congrArg Subtype.val e
  rintro ⟨_, ⟨y, x⟩, rfl⟩
  obtain ⟨a, b, m, e⟩ := k x
  refine ⟨y + b, ((Submodule.Quotient.eq _).2 ?_).symm⟩
  convert Submodule.mem_comap.1 (Submodule.smul_top_le_comap_smul_top _ (c ∘ₗ .inr _ _ _) m) using 1
  ext; simp [c, e]

theorem exists_lift_ring {T : Type} [CommRing T] [IsCNL A] (f : T →+* A) (C : Subring A) (l : A →+ A) (lin : ∀ b ∈ C, ∀ x, l (b * x) = b * l x) (J : Ideal T)
    (_ : IsAdicComplete J T) (gen : J ≤ .span {c | c ∈ J ∧ f c ∈ C}) (le : J.map f ≤ maximalIdeal A) (k : ∀ x, ∃ a b, x - a ∈ J ∧ l (f a) = f b) (x) : ∃ y, f y = l (f x) := by
  obtain ⟨_, rfl⟩ : ∃ _ : Algebra T A, algebraMap T A = f := ⟨f.toAlgebra, rfl⟩
  let S := C.comap (algebraMap T A)
  obtain ⟨I, rfl⟩ : ∃ I : Ideal S, I.map (algebraMap S T) = J := ⟨J.comap (algebraMap S T), Ideal.map_comap_le.antisymm
    (gen.trans (Ideal.span_le.2 fun c m => Ideal.mem_map_of_mem (algebraMap S T) (x := ⟨c, m.2⟩) m.1))⟩
  have : IsPrecomplete I T := (IsPrecomplete.map_algebraMap_iff (S := T)).1 inferInstance
  have : IsHausdorff I A := IsHausdorff.of_map (J := maximalIdeal A) (by rwa [Ideal.map_map] at le)
  exact exists_lift I ((Algebra.linearMap T A).restrictScalars S) ⟨⟨fun x => l (algebraMap T A x), by simp⟩,
    fun c x => show l (algebraMap T A (c.1 * x)) = c.1 • _ by rw [map_mul, lin _ c.2, Algebra.smul_def]⟩ (by rw [Ideal.smul_top_eq_map]; exact k) x

end ArtinAllFields.EF.MC.Tr
