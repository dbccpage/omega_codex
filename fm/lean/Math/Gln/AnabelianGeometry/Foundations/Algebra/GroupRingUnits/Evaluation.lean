import Gln.AnabelianGeometry.Foundations.Algebra.GroupRingUnits.UnramifiedCoefficients
noncomputable section
open Classical PadicSections.G.FunctionFieldLanglands.GroupRingUnramifiedFrobenius PadicSections.G.AugmentationDecomposition PadicSections.G.UnramifiedCoefficients
namespace PadicSections.G.Evaluation₅
section
variable {G : Fin 2 → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
def piN (N : ∀ i, OpenNormalSubgroup (G i)) : OpenNormalSubgroup (∀ i, G i) where
  toSubgroup := Subgroup.pi Set.univ fun i => (N i).toSubgroup
  isOpen' := isOpen_set_pi Set.finite_univ fun i _ => (N i).isOpen
  isNormal' := ⟨fun a ha g i hi => (N i).isNormal'.conj_mem _ (ha i hi) _⟩
theorem mem_piOpenNormalSubgroup {N : ∀ i, OpenNormalSubgroup (G i)} {g : ∀ i, G i} : g ∈ (piN N).toSubgroup ↔ ∀ i, g i ∈ N i :=
  ⟨fun h i => h i trivial, fun h i _ => h i⟩
theorem ppow {l : ℕ} [Fact l.Prime] {De : ∀ i, Subgroup (G i)} {F : ∀ i, G i} (h : ∀ i, Fre l (De i) (F i))
    (N : ∀ i, OpenNormalSubgroup (G i)) (d : ∀ i, G i) (hd : ∀ i, d i ∈ De i) : ∃ k, d ^ l ^ k ∈ (piN N).toSubgroup := by
  have : ∀ i, ∃ k, d i ^ l ^ k ∈ N i := fun i => by
    obtain ⟨k, hk⟩ := (h i).2.2.2.1 (N i) ⟨_, d i, hd i, rfl⟩
    exact ⟨k, (QuotientGroup.eq_one_iff _).1 (congrArg Subtype.val hk)⟩
  choose k hk using this
  refine ⟨k 0 + k 1, mem_piOpenNormalSubgroup.2 (Fin.forall_fin_two.2 ⟨?_, ?_⟩)⟩
  · rw [Pi.pow_apply, pow_add, pow_mul]; exact pow_mem (hk 0) _
  · rw [Pi.pow_apply, add_comm, pow_add, pow_mul]; exact pow_mem (hk 1) _
theorem mem_of_isOpen_of_generators_mem [∀ i, IsTopologicalGroup (G i)] {l : ℕ} [Fact l.Prime] {De : ∀ i, Subgroup (G i)} {F : ∀ i, G i} (h : ∀ i, Fre l (De i) (F i))
    (H : Subgroup (∀ i, G i)) (hH : IsOpen (H : Set (∀ i, G i))) (h1 : ∀ d : ∀ i, G i, (∀ i, d i ∈ De i) → d ∈ H)
    (h2 : ∀ i, Pi.mulSingle i (F i) ∈ H) (g : ∀ i, G i) : g ∈ H := by
  refine Subgroup.pi_mem_of_mulSingle_mem g fun i => ?_
  have := gen (h i) (H.comap (MonoidHom.mulSingle G i)) (hH.preimage (continuous_mulSingle i)) (fun d hd => h1 _ fun j => by
    by_cases e : j = i
    · subst e; simpa using hd
    · simp [e]) (h2 i)
  have h3 : g i ∈ H.comap (MonoidHom.mulSingle G i) := by rw [this]; trivial
  exact h3
theorem subN [∀ i, IsTopologicalGroup (G i)] [∀ i, CompactSpace (G i)] [∀ i, TotallyDisconnectedSpace (G i)]
    (H : Subgroup (∀ i, G i)) (hH : IsOpen (H : Set (∀ i, G i))) : ∃ N, (piN N).toSubgroup ≤ H := by
  choose N hN using fun i => ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
    (hH.preimage (continuous_mulSingle i)) (by simp)
  exact ⟨N, fun g hg => Subgroup.pi_mem_of_mulSingle_mem g fun i => hN i (mem_piOpenNormalSubgroup.1 hg i)⟩
end
def piH {A B : Fin 2 → Type} [∀ i, Group (A i)] [∀ i, Group (B i)] (f : ∀ i, A i →* B i) : (∀ i, A i) →* ∀ i, B i where
  toFun g i := f i (g i)
  map_one' := by ext; simp
  map_mul' a b := by ext; simp
@[simp] theorem piMonoidHom_apply {A B : Fin 2 → Type} [∀ i, Group (A i)] [∀ i, Group (B i)] (f : ∀ i, A i →* B i) (g : ∀ i, A i) (i : Fin 2) :
    piH f g i = f i (g i) := rfl
variable {r : Fin 2 → ℕ}
def xg (r : Fin 2 → ℕ) (i : Fin 2) (k : Fin (r i)) : ∀ i, FreeGroup (Fin (r i)) := Pi.mulSingle i (FreeGroup.of k)
theorem closure_range_xg_eq_top : Subgroup.closure (Set.range fun p : Σ i, Fin (r i) => xg r p.1 p.2) = ⊤ := by
  rw [eq_top_iff]
  refine fun g _ => Subgroup.pi_mem_of_mulSingle_mem g fun i => ?_
  have : ⊤ ≤ (Subgroup.closure (Set.range fun p : Σ i, Fin (r i) => xg r p.1 p.2)).comap (MonoidHom.mulSingle _ i) := by
    rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
    rintro _ ⟨k, rfl⟩
    exact Subgroup.subset_closure ⟨⟨i, k⟩, rfl⟩
  exact this (Subgroup.mem_top (g i))
def ph (w : ∀ i, Fin (r i) → FreeGroup (Fin (r i))) (i : Fin 2) : (∀ i, FreeGroup (Fin (r i))) →* ∀ i, FreeGroup (Fin (r i)) :=
  piH fun j => if i = j then FreeGroup.lift (w j) else MonoidHom.id _
theorem ph_apply_self_eq_freeGroup_lift (w : ∀ i, Fin (r i) → FreeGroup (Fin (r i))) (i : Fin 2) (g : ∀ i, FreeGroup (Fin (r i))) :
    ph w i g i = FreeGroup.lift (w i) (g i) := by simp [ph]
theorem substitution_apply_of_ne (w : ∀ i, Fin (r i) → FreeGroup (Fin (r i))) {i j : Fin 2} (h : i ≠ j) (g : ∀ i, FreeGroup (Fin (r i))) :
    ph w i g j = g j := by simp [ph, h]
theorem ph_xg_of_ne (w : ∀ i, Fin (r i) → FreeGroup (Fin (r i))) (i j : Fin 2) (k : Fin (r j)) (h : i ≠ j) : ph w i (xg r j k) = xg r j k := by
  ext a
  by_cases e : i = a
  · subst e; rw [ph_apply_self_eq_freeGroup_lift]; simp [xg, h]
  · exact substitution_apply_of_ne w e _
theorem substitution_conj_mem_piOpenNormalSubgroup {G : Fin 2 → Type} [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)] (N : ∀ i, OpenNormalSubgroup (G i))
    (π : ∀ i, FreeGroup (Fin (r i)) →* G i) (F : ∀ i, G i) (w : ∀ i, Fin (r i) → FreeGroup (Fin (r i)))
    (hw : ∀ i j, (π i (w i j))⁻¹ * (F i * π i (FreeGroup.of j) * (F i)⁻¹) ∈ N i) (i : Fin 2) (g : ∀ i, FreeGroup (Fin (r i))) :
    (piH π (ph w i g))⁻¹ * (Pi.mulSingle i (F i) * piH π g * (Pi.mulSingle i (F i))⁻¹) ∈ (piN N).toSubgroup := by
  refine mem_piOpenNormalSubgroup.2 fun a => ?_
  by_cases e : i = a
  · subst e
    have : (QuotientGroup.mk' (N i).toSubgroup).comp ((π i).comp (FreeGroup.lift (w i))) =
        (QuotientGroup.mk' (N i).toSubgroup).comp ((MulAut.conj (F i)).toMonoidHom.comp (π i)) := by
      ext j
      have : FreeGroup.lift (w i) (FreeGroup.of j) = w i j := by simp
      simp only [MonoidHom.comp_apply, this]
      exact QuotientGroup.eq.2 (hw i j)
    have h2 := QuotientGroup.eq.1 (DFunLike.congr_fun this (g i))
    simp only [Pi.mul_apply, Pi.inv_apply, piMonoidHom_apply, ph_apply_self_eq_freeGroup_lift, Pi.mulSingle_eq_same]
    exact h2
  · simp [substitution_apply_of_ne w e, Pi.mulSingle_eq_of_ne (Ne.symm e)]
theorem aug_dom {O A B : Type} [CommRing O] (s : A → B) (u : MonoidAlgebra O A) :
    ((MonoidAlgebra.mapDomain s u).coeff.sum fun _ c => c) = u.coeff.sum fun _ c => c :=
  Finsupp.sum_mapDomain_index (fun _ => rfl) fun _ _ _ => rfl
theorem lift_u {O Γ G Q : Type} [CommRing O] [Group Γ] [Group G] [Group Q] (q : Γ →* Q) (p : G →* Q) (u : MonoidAlgebra O G)
    (h : ∀ g ∈ u.coeff.support, ∃ w, q w = p g) : ∃ v : MonoidAlgebra O Γ, (v.coeff.sum fun _ c => c) = (u.coeff.sum fun _ c => c) ∧
      MonoidAlgebra.mapDomainAlgHom O O q v = MonoidAlgebra.mapDomainAlgHom O O p u := by
  choose! s hs using h
  refine ⟨MonoidAlgebra.mapDomain s u, aug_dom s u, MonoidAlgebra.coeff_injective ?_⟩
  show Finsupp.mapDomain q (Finsupp.mapDomain s u.coeff) = Finsupp.mapDomain p u.coeff
  rw [← Finsupp.mapDomain_comp]
  exact Finsupp.mapDomain_congr hs
theorem supp_push {O Γ Q : Type} [CommRing O] [Group Γ] [Group Q] (q : Γ →* Q) (v : MonoidAlgebra O Γ) :
    ∀ g ∈ (MonoidAlgebra.mapDomainAlgHom O O q v).coeff.support, g ∈ q.range := by
  intro g hg
  obtain ⟨w, -, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support (f := q) (s := v.coeff) hg)
  exact ⟨w, rfl⟩
theorem ev_eq {O G R : Type} [CommRing O] [Group G] [CommRing R] [Algebra O R] {d : ℕ} (ρ : G →* GL (Fin d) R) (u : MonoidAlgebra O G) :
    ev ρ u = monoidAlgebraLiftUnits O ρ u := mp_eq ρ u
end PadicSections.G.Evaluation₅
