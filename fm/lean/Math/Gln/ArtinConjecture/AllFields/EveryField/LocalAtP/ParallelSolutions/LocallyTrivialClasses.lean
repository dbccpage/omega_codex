import Gln.ArtinConjecture.AllFields.EveryField.FieldsWeightsLevelsLemmas
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Representations.Models
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
open ArtinSoluble ArtinSoluble.CA Function Matrix Module Submodule
variable {R κ ι Λ : Type} [CommRing R] [Field κ] [Fintype ι] [DecidableEq ι]

theorem rank_open (X : Set (ι → R)) (f : R →+* κ) : ∃ u, f u ≠ 0 ∧ ∀ (k : Type) [Field k] (g : R →+* k), g u ≠ 0 →
    finrank κ (span κ ((f ∘ ·) '' X)) ≤ finrank k (span k ((g ∘ ·) '' X)) := by
  obtain ⟨s, sX, -, sp, li⟩ := exists_linearIndepOn_extension (linearIndepOn_empty κ fun x : ι → R => f ∘ x) X.empty_subset
  obtain ⟨t, -, st, sp', li'⟩ := exists_linearIndepOn_extension li s.subset_univ
  have e : ι ≃ t := (Pi.basisFun κ ι).indexEquiv <| .mk li' <| (Pi.basisFun κ ι).span_eq.ge.trans <| span_le.2 <| Set.range_subset_iff.2 fun i => by
    rw [← Set.image_eq_range fun x : ι → R => f ∘ x]
    exact sp' ⟨Pi.single i 1, trivial, by ext; simp [Pi.single_apply]⟩
  have key (k : Type) [Field k] (g : R →+* k) : g (of fun i => (e i).1).det ≠ 0 ↔ LinearIndepOn k (fun x : ι → R => g ∘ x) t := by
    rw [g.map_det, ← isUnit_iff_ne_zero, ← isUnit_iff_isUnit_det, ← linearIndependent_rows_iff_isUnit]
    exact linearIndependent_equiv' e rfl
  refine ⟨_, (key κ f).2 li', fun k _ g h => ?_⟩
  have := li.finite; let _ := Fintype.ofFinite s
  refine (finrank_mono (span_le.2 sp)).trans (le_trans ?_ (finrank_mono (span_mono (Set.image_mono sX))))
  rw [Set.image_eq_range, Set.image_eq_range, finrank_span_eq_card li, finrank_span_eq_card (((key k g).1 h).mono st)]

theorem exact_open {α : Type} (X : α → ι → R) (Y : Set (ι → R)) (z : ∀ y ∈ Y, ∀ a, X a ⬝ᵥ y = 0) (f : R →+* κ)
    (h : ∀ v, (∀ a, f ∘ X a ⬝ᵥ v = 0) → v ∈ span κ ((f ∘ ·) '' Y)) :
    ∃ u, f u ≠ 0 ∧ ∀ (k : Type) [Field k] (g : R →+* k), g u ≠ 0 → ∀ v, (∀ a, g ∘ X a ⬝ᵥ v = 0) → v ∈ span k ((g ∘ ·) '' Y) := by
  have key {k : Type} [Field k] (g : R →+* k) : ∃ W : Submodule k (ι → k), (∀ v, v ∈ W ↔ ∀ a, g ∘ X a ⬝ᵥ v = 0) ∧
      finrank k (span k ((g ∘ ·) '' Set.range X)) + finrank k W = Fintype.card ι := by
    refine ⟨((span k ((g ∘ ·) '' Set.range X)).map (dotProductEquiv k ι).toLinearMap).dualCoannihilator, fun v => ?_, ?_⟩
    · rw [map_span, ← SetLike.mem_coe, coe_dualCoannihilator_span]; simp
    · rw [← (dotProductEquiv k ι).finrank_map_eq, Subspace.finrank_add_finrank_dualCoannihilator_eq]; simp
  obtain ⟨u, u0, hu⟩ := rank_open (Set.range X) f
  obtain ⟨w, w0, hw⟩ := rank_open Y f
  refine ⟨u * w, by simp [u0, w0], fun k _ g ne v hv => ?_⟩
  rw [map_mul, mul_ne_zero_iff] at ne
  obtain ⟨W, a, b⟩ := key f; obtain ⟨W', a', b'⟩ := key g
  have := hu k g ne.1; have := hw k g ne.2
  have := finrank_mono (s := W) fun v m => h v ((a v).1 m)
  refine (eq_of_le_of_finrank_le (S₁ := span k ((g ∘ ·) '' Y)) (S₂ := W') (span_le.2 ?_) (by omega)).ge ((a' v).2 hv)
  rintro _ ⟨y, m, rfl⟩
  exact (a' _).2 fun i => by rw [← g.map_dotProduct, z y m, map_zero]

variable {p : ℕ} [Fact p.Prime] {G : Subgroup (𝔾 p)} [CommRing Λ]

variable (Λ) in
def Det [Algebra Λ R] (ρ : MatRep G ι R) (S Z : Set (Place p)) : Prop :=
  ∀ y ∈ ρ.cocycles Λ S, y ∈ trivialOn ρ.lin Z → ∃ x, ∀ g, ρ.lin g x - x = y g

theorem Det.isOpen {K : LimitField p} {S Z : Set (Place p)} [IsCNL R] [Algebra R κ] {ρ : MatRep K.toSubgroup ι R} (hρ : ρ.IsRep R S)
    (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) {σ : Type} [Fintype σ] (v : σ → Place p) (mem : ∀ s, v s ∈ Z)
    (cov : ∀ w ∈ Z, ∃ s, ∃ g : K.toSubgroup, g • v s = w)
    (lift : ∀ s, localInv (ρ.base κ).lin (v s) ≤ span κ ((algebraMap R κ ∘ ·) '' localInv ρ.lin (v s))) (h : Det R (ρ.base κ) S Z) :
    ∃ u, algebraMap R κ u ≠ 0 ∧ ∀ (k : Type) [Field k] [Algebra R k], algebraMap R k u ≠ 0 → Det R (ρ.base k) S Z := by
  classical
  obtain ⟨m, n, D, u, -, P, -⟩ := hρ.exists_presents_Z1 hK hS
  obtain ⟨α, X, hX⟩ : ∃ (α : Type) (X : α → Fin n ⊕ σ × ι → R), ∀ {k : Type} [CommRing k] (f : R →+* k) (x) (z : σ → ι → k),
      (∀ a, f ∘ X a ⬝ᵥ Sum.elim x (uncurry z) = 0) ↔
        D.map f *ᵥ x = 0 ∧ ∀ s (g : K.toSubgroup), g • v s = v s → (u g).map f *ᵥ x = (ρ g).map f *ᵥ z s - z s := by
    refine ⟨Fin m ⊕ (Σ s, {g : K.toSubgroup // g • v s = v s}) × ι, Sum.elim (fun a => Sum.elim (D a) 0)
      fun a => Sum.elim (u a.1.2 a.2) fun b => -if b.1 = a.1.1 then (ρ a.1.2 - 1) a.2 b.2 else 0, fun f x z => ?_⟩
    simp [dotProduct, mulVec, funext_iff, Fintype.sum_prod_type, apply_ite f, sub_mul, one_apply, add_neg_eq_zero, Sigma.forall, -neg_sub]
  have Pk (k : Type) [Field k] [Algebra R k] : Set.BijOn (fun x g => (u g).map (algebraMap R k) *ᵥ x) {x | D.map (algebraMap R k) *ᵥ x = 0}
    ((ρ.base k).cocycles R S) := P.base_cocycle k k
  have mv {k a b : Type} [CommRing k] [Fintype b] (f : R →+* k) (M : Matrix a b R) (x) : M.map f *ᵥ (f ∘ x) = f ∘ (M *ᵥ x) :=
    funext fun i => (f.map_mulVec M x i).symm
  have (i : ι) : ∃ x, D *ᵥ x = 0 ∧ (fun g => u g *ᵥ x) = fun g => ρ g *ᵥ Pi.single i 1 - Pi.single i 1 := (P R).surjOn (hρ.cobd (M := R) (Pi.single i 1))
  choose c c0 hc using this
  let Y := {y | (∀ a, X a ⬝ᵥ y = 0) ∧ ∃ b, ∀ g, u g *ᵥ (y ∘ .inl) = ρ g *ᵥ b - b}
  obtain ⟨w, w0, H⟩ := exact_open X Y (fun _ h => h.1) (algebraMap R κ) fun y e => by
    obtain ⟨x, z, rfl⟩ : ∃ x z, Sum.elim x (uncurry z) = y := ⟨y ∘ .inl, curry (y ∘ .inr), by simp⟩
    rw [hX] at e
    have cy : IsContCocycle R (ρ.base κ).lin _ _ := (Pk κ).mapsTo e.1
    obtain ⟨b, hb⟩ := h _ cy fun w m => by obtain ⟨s, g, rfl⟩ := cov w m; exact ⟨_, cy.trivial_smul (x := z s) (e.2 s) g⟩
    have hb (g) : (ρ g).map (algebraMap R κ) *ᵥ b - b = (u g).map (algebraMap R κ) *ᵥ x := hb g
    have ex : x = ∑ i, b i • algebraMap R κ ∘ c i := (Pk κ).injOn e.1 (by simp [mulVec_sum, mulVec_smul, mv, c0]) <| funext fun g => by
      simp only [← hb, mulVec_sum, mulVec_smul, mv, fun i => congrFun (hc i) g]
      ext j; simp [mulVec, dotProduct, Pi.single_apply, mul_sub, mul_comm]
    let j (s) : (ι → κ) →ₗ[κ] Fin n ⊕ σ × ι → κ := .pi (Sum.elim 0 fun a => if a.1 = s then .proj a.2 else 0)
    rw [show Sum.elim x (uncurry z) = ∑ i, b i • algebraMap R κ ∘ Sum.elim (c i) (uncurry fun _ : σ => Pi.single i 1) + ∑ s, j s (z s - b) by
      ext (a | ⟨s, i⟩) <;> simp [ex, j, Pi.single_apply, DFunLike.ite_apply]]
    refine add_mem (sum_mem fun i _ => smul_mem _ _ (subset_span (Set.mem_image_of_mem _ ?_))) (sum_mem fun s _ => ?_)
    · exact ⟨(hX (.id R) _ _).2 ⟨c0 i, fun _ g _ => congrFun (hc i) g⟩, _, congrFun (hc i)⟩
    refine mem_comap.1 (span_le.2 ?_ (lift s (x := z s - b) fun g m => ?_))
    · rintro _ ⟨t, m, rfl⟩
      refine mem_comap.2 (subset_span ⟨Sum.elim 0 (uncurry fun a => if a = s then t else 0), ⟨(hX (.id R) _ _).2 ⟨by simp, fun a g d => ?_⟩, 0, by simp⟩, ?_⟩)
      · split_ifs with e
        · rw [mulVec_zero]; exact (sub_eq_zero.2 (m g (e ▸ d))).symm
        · simp
      · ext (a | ⟨a, i⟩); simp [j]; by_cases e : a = s <;> simp [j, e]
    · rw [map_sub, sub_eq_sub_iff_sub_eq_sub]; exact ((hb g).trans (e.2 s g m)).symm
  refine ⟨w, w0, fun k _ _ ne y cy tr => ?_⟩
  obtain ⟨x, d, rfl⟩ := (Pk k).surjOn cy
  choose z hz using fun s => tr _ (mem s)
  have : span k ((algebraMap R k ∘ ·) '' Y) ≤ (LinearMap.range (cobd (ρ.base k).lin)).comap
      (.pi fun g => ((u g).map (algebraMap R k)).mulVecLin ∘ₗ .funLeft k k Sum.inl) := by
    rw [span_le]; rintro _ ⟨y, ⟨-, b, e⟩, rfl⟩
    refine ⟨algebraMap R k ∘ b, funext fun g => ?_⟩
    change (ρ g).map (algebraMap R k) *ᵥ (algebraMap R k ∘ b) - algebraMap R k ∘ b = (u g).map (algebraMap R k) *ᵥ (algebraMap R k ∘ (y ∘ .inl))
    rw [mv, mv, e]; ext; simp
  exact (this (H k _ ne _ ((hX (algebraMap R k) x z).2 ⟨d, hz⟩))).imp fun _ => congrFun

variable {D : Setting p} {A : D.Cls} [IsCNL Λ] [Algebra Λ κ]

theorem Det.far {K : LimitField p} {ρ : MatRep K.toSubgroup ι κ} (S : A.Level) (hρ : ρ.IsRep Λ S.1.set) (hK : TotallyComplex K.toSubgroup)
    (hS : IsLevel K S.1.set) (h : Det Λ ρ S.1.set A.set) : ∀ᶠ T : A.Level in Filter.atTop, Det Λ ρ T.1.set (T.1.set \ pPlaces p) := by
  have := Selmer.finite_cocycles hK (S := S.1.set) hS hρ
  let W (T : A.Level) := (trivialOn ρ.lin (T.1.set \ pPlaces p)).comap (ρ.cocycles Λ S.1.set).subtype
  have anti : Antitone W := fun _ _ l _ h w m => h w ⟨l m.1, m.2⟩
  obtain ⟨_, ⟨T, rfl⟩, min⟩ := wellFounded_lt.has_min (Set.range W) ⟨_, S, rfl⟩
  filter_upwards [Filter.eventually_ge_atTop T] with V le y c tr
  have c' : y ∈ ρ.cocycles Λ S.1.set := ⟨c.mul, c.cont, fun g i => by
    obtain ⟨w, n, m⟩ := id i
    by_cases v : w ∈ V.1.set
    · obtain ⟨x, e⟩ := tr w ⟨v, fun m => n (S.1.isLevel.2 m)⟩
      refine (e g (Place.mem_D.1 (w.I_le_D m))).trans (sub_eq_zero.2 (?_ : ρ g *ᵥ x = x))
      rw [hρ.unr g i, one_mulVec]
    · exact c.unr g ⟨w, v, m⟩⟩
  exact h y c' fun w m => ((anti (T.le_add m)).eq_of_not_lt (min _ ⟨_, rfl⟩)).ge (anti le (x := ⟨y, c'⟩) tr) w
    ⟨T.mem_add m, (A.moving w m).not_mem_pPlaces⟩

theorem dense (A : D.Cls) (le : D.Γ ≤ G) {C : Set G} (c : IsClosed C) (h : ∀ w ∈ A.set, ∀ g : G, g • w = w → ↑g ∈ D.Γ → g ∈ C) (g : G)
    (m : ↑g ∈ D.Γ) : g ∈ C := by
  obtain ⟨C, cl, rfl⟩ := isClosed_induced_iff.1 c
  by_contra n
  obtain ⟨M, hM⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one (U := (g.1 * ·) ⁻¹' Cᶜ)
    (cl.isOpen_compl.preimage (continuous_const_mul g.1)) (by simpa using n)
  obtain ⟨w, a, -, -, φ, f, e⟩ := A.dense g m M.toOpenSubgroup ∅ Set.finite_empty
  have d := (Place.isFrob_top.2 f).mem_D
  exact hM e (by simpa using h w a ⟨φ, le (A.split w a d)⟩ (Place.mem_D.1 d) (A.split w a d))

theorem isClosed_ker {T W : Type} [TopologicalSpace T] [AddCommGroup W] [Module κ W] [FiniteDimensional κ W] (f : T → W →ₗ[κ] ι → κ)
    (c : ∀ m i, IsCont Λ (f · m i)) : IsClosed {t | ∃ m, f t m = 0 ∧ m ≠ 0} := by
  refine ⟨isOpen_iff_forall_mem_open.2 fun t n => ?_⟩
  obtain ⟨P, e⟩ := (f t).exists_leftInverse_of_injective (not_not.1 (mt (Submodule.ne_bot_iff _).1 n))
  let b := finBasis κ W
  have : IsCont Λ fun t => (P ∘ₗ f t).det := by
    simp only [← LinearMap.det_toMatrix b]
    exact .det fun i j => ((IsCont.pi (c (b j))).map ((b.coord i ∘ₗ P).restrictScalars Λ)).congr fun t => by simp [LinearMap.toMatrix_apply]
  exact ⟨{t | (P ∘ₗ f t).det ≠ 0}, fun t h ⟨m, z, ne⟩ => h (LinearMap.det_eq_zero_iff_ker_ne_bot.2 ((Submodule.ne_bot_iff _).2 ⟨m, by simp [z], ne⟩)), this.isOpen_ne 0, by simp [e]⟩

end ArtinAllFields.EF.LocalAtP.TwistedMatrixFreeness
