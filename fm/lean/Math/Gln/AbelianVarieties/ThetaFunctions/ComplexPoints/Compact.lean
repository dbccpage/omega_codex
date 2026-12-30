import Gln.AbelianVarieties.ThetaFunctions.Reduction.ValuativeLift
import Gln.AbelianVarieties.ThetaFunctions.ComplexPoints.PointwiseConvergence

namespace Five.ComplexPointConvergence

open CategoryTheory AlgebraicGeometry MonObj ValuativeLift Filter Topology TensorProduct
open Algebra.TensorProduct (productMap includeLeft includeRight)
variable {F R S T : Type} [Field F] [CommRing R] [Algebra F R] [CommRing S] [Algebra F S] [CommRing T]
  [Algebra F T] {X Y : Over (Spec (.of F))}

variable (F R) in
noncomputable abbrev sO : Over (Spec (.of F)) := Over.mk (sp (algebraMap F R))

noncomputable def tr (φ : R →ₐ[F] S) : sO F S ⟶ sO F R :=
  Over.homMk (sp φ.toRingHom) ((sp_comp _ _).symm.trans (congrArg sp φ.comp_algebraMap))

theorem tr_comp (φ : R →ₐ[F] S) (ψ : S →ₐ[F] T) : tr (ψ.comp φ) = tr ψ ≫ tr φ :=
  Over.OverMorphism.ext (sp_comp φ.toRingHom ψ.toRingHom)

noncomputable abbrev lf (h : sO F R ⟶ X) : Spec (.of R) ⟶ X.left := h.left

theorem exists_alg (θ : sO F R ⟶ X) {P : sO F S ⟶ X} {z : R →+* S} (h : lf P = sp z ≫ lf θ) :
    ∃ w : R →ₐ[F] S, P = tr w ≫ θ ∧ ∀ a, w a = z a := by
  have h0 : lf θ ≫ X.hom = sp (algebraMap F R) := Over.w θ
  have h1 : sp (z.comp (algebraMap F R)) = sp (algebraMap F S) := by
    rw [sp_comp, ← h0, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (specMap_inj₄ h1)⟩, Over.OverMorphism.ext h, fun _ => rfl⟩

theorem exists_chart_at {Ω : Type} [Field Ω] [Algebra F Ω] (P : sO F Ω ⟶ X) :
    ∃ (R : Type) (_ : CommRing R) (_ : Algebra F R) (θ : sO F R ⟶ X) (_ : IsOpenImmersion (lf θ))
      (w : R →ₐ[F] Ω), P = tr w ≫ θ := by
  obtain ⟨R, θ, _, hy, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (U := ⊤) (x := lf P (IsLocalRing.closedPoint Ω)) trivial
  obtain ⟨a, ha⟩ := exists_eq_specMap₃ (R := F) (S := R) (θ ≫ X.hom)
  let _ := a.toAlgebra
  obtain ⟨z, hz⟩ := local_rep (R := R) θ _ hy
  obtain ⟨w, hw, -⟩ := exists_alg (R := R) (Over.homMk θ ha) hz
  exact ⟨R, _, _, _, ‹_›, w, hw⟩

variable [Algebra F ℂ]

theorem loc (θ : sO F R ⟶ X) [IsOpenImmersion (lf θ)] (h : sO F S ⟶ X) {Ω : Type} [Field Ω]
    {z₀ : S →+* Ω} {w₀ : R →+* Ω} (e : sp z₀ ≫ lf h = sp w₀ ≫ lf θ) :
    ∃ (f : S) (g : R → S) (k : R → ℕ), z₀ f ≠ 0 ∧ (∀ a, w₀ a * z₀ f ^ k a = z₀ (g a)) ∧
      ∀ z : S →ₐ[F] ℂ, z f ≠ 0 → ∃ w, tr z ≫ h = tr w ≫ θ ∧ ∀ a, w a = z (g a) / z f ^ k a := by
  obtain ⟨f, h1, h2⟩ := exists_basic ((lf θ).isOpenEmbedding.isOpen_range.preimage (lf h).continuous)
    (q := PrimeSpectrum.comap z₀ (IsLocalRing.closedPoint Ω))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint Ω)) e).symm⟩
  obtain ⟨g, k, h3⟩ := away (lf θ) (lf h) f h2
  have h0 : z₀ f ≠ 0 := fun e => h1 (Ideal.mem_comap.2 (e ▸ Ideal.zero_mem _))
  refine ⟨f, g, k, h0, ?_, fun z hz => ?_⟩
  · obtain ⟨w, h4, h5⟩ := h3 Ω z₀ h0
    rwa [rep_unique _ (e.symm.trans h4)]
  · obtain ⟨w, h4, h5⟩ := h3 ℂ z.toRingHom hz
    obtain ⟨u, h6, h7⟩ := exists_alg θ (P := tr z ≫ h) h4
    exact ⟨u, h6, fun a => by rw [h7, eq_div_iff (pow_ne_zero _ hz)]; exact h5 a⟩

scoped instance : TopologicalSpace (sO F ℂ ⟶ X) where
  IsOpen U := ∀ (R : Type) [CommRing R] [Algebra F R] (h : sO F R ⟶ X),
    IsOpen ((fun w : R →ₐ[F] ℂ => tr w ≫ h) ⁻¹' U)
  isOpen_univ _ _ _ _ := isOpen_univ
  isOpen_inter _ _ h1 h2 R _ _ h := (h1 R h).inter (h2 R h)
  isOpen_sUnion s hs R _ _ h := by
    rw [Set.preimage_sUnion]
    exact isOpen_biUnion fun t ht => hs t ht R h

theorem cont_tr (h : sO F R ⟶ X) : Continuous fun w : R →ₐ[F] ℂ => tr w ≫ h :=
  ⟨fun _ hU => hU R h⟩

theorem cont_of {Z : Type} [TopologicalSpace Z] {c : (sO F ℂ ⟶ X) → Z}
    (hc : ∀ (R : Type) [CommRing R] [Algebra F R] (h : sO F R ⟶ X),
      Continuous fun w : R →ₐ[F] ℂ => c (tr w ≫ h)) : Continuous c :=
  ⟨fun _ hU R _ _ h => hU.preimage (hc R h)⟩

theorem cont_comp (φ : X ⟶ Y) : Continuous fun P : sO F ℂ ⟶ X => P ≫ φ :=
  cont_of fun _ _ _ h => by simpa only [Category.assoc] using cont_tr (h ≫ φ)

theorem open_emb (θ : sO F R ⟶ X) [IsOpenImmersion (lf θ)] :
    IsOpenEmbedding fun w : R →ₐ[F] ℂ => tr w ≫ θ := by
  have inj : Function.Injective fun w : R →ₐ[F] ℂ => tr w ≫ θ := fun w w' e =>
    AlgHom.coe_ringHom_injective (rep_unique (lf θ) (congrArg lf e))
  refine .of_continuous_injective_isOpenMap (cont_tr θ) inj fun V hV S _ _ h => ?_
  rw [isOpen_iff_mem_nhds]
  rintro z₀ ⟨w₀, hw, e⟩
  obtain ⟨f, g, k, h0, -, h1⟩ := loc θ h (congrArg lf e.symm)
  have := Nonempty.intro w₀
  choose! W h2 h3 using h1
  have h4 : ∀ᶠ z in 𝓝 z₀, z f ≠ 0 := (cont_ev f).continuousAt.eventually_ne h0
  have h5 : Tendsto W (𝓝 z₀) (𝓝 w₀) := tendsto_iff.2 fun a => by
    rw [inj (e.trans (h2 z₀ h0)), h3 z₀ h0]
    exact (((cont_ev (g a)).tendsto z₀).div (((cont_ev f).tendsto z₀).pow _)
      (pow_ne_zero _ h0)).congr' (h4.mono fun z hz => (h3 z hz a).symm)
  filter_upwards [h4, h5.eventually (hV.mem_nhds hw)] with z h6 h7
  exact ⟨W z, h7, (h2 z h6).symm⟩

theorem mul_tr [MonObj X] (θ : sO F R ⟶ X) (κ : sO F S ⟶ X) (u : R →ₐ[F] ℂ) (w : S →ₐ[F] ℂ) :
    (tr u ≫ θ) * (tr w ≫ κ) =
      tr (productMap u w) ≫ ((tr includeLeft ≫ θ) * (tr includeRight ≫ κ)) := by
  rw [MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← tr_comp, ← tr_comp,
    Algebra.TensorProduct.productMap_left, Algebra.TensorProduct.productMap_right]

theorem cont_product : Continuous fun x : (R →ₐ[F] ℂ) × (S →ₐ[F] ℂ) => productMap x.1 x.2 :=
  emb.continuous_iff.2 (continuous_pi fun s => by
    induction s using TensorProduct.induction_on with
    | zero => simpa using continuous_const
    | tmul a b => exact ((cont_ev a).comp continuous_fst).mul ((cont_ev b).comp continuous_snd)
    | add a b h k => exact (h.add k).congr fun x => (map_add _ _ _).symm)

instance [GrpObj X] : IsTopologicalGroup (sO F ℂ ⟶ X) where
  continuous_inv := cont_comp _
  continuous_mul := continuous_iff_continuousAt.2 fun ⟨P, Q⟩ => by
    obtain ⟨R, _, _, θ, _, u, rfl⟩ := exists_chart_at P
    obtain ⟨S, _, _, κ, _, w, rfl⟩ := exists_chart_at Q
    refine (((open_emb θ).prodMap (open_emb κ)).continuousAt_iff (x := (u, w))).1
      (Continuous.continuousAt ?_)
    exact ((cont_tr _).comp cont_product).congr fun x => (mul_tr θ κ x.1 x.2).symm

section
variable {α : Type} (𝒰 : Ultrafilter α)

local notation "E" => Germ (𝒰 : Filter α) ℂ

noncomputable def gm : (α → ℂ) →+* E := Germ.coeRingHom _

noncomputable def bd : ValuationSubring E where
  carrier := {x | ∃ a C, x = gm 𝒰 a ∧ ∀ᶠ j in 𝒰, ‖a j‖ ≤ C}
  mul_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a * b, C * D, by simp, (h.and k).mono fun j h => norm_mul_le_of_le h.1 h.2⟩
  one_mem' := ⟨1, 1, by simp, by simp⟩
  add_mem' := by
    rintro _ _ ⟨a, C, rfl, h⟩ ⟨b, D, rfl, k⟩
    exact ⟨a + b, C + D, by simp, (h.and k).mono fun j h => norm_add_le_of_le h.1 h.2⟩
  zero_mem' := ⟨0, 0, by simp, by simp⟩
  neg_mem' := by
    rintro _ ⟨a, C, rfl, h⟩
    exact ⟨-a, C, by simp, by simpa using h⟩
  mem_or_inv_mem' x := by
    obtain ⟨a, rfl⟩ : ∃ a, gm 𝒰 a = x := Quotient.mk''_surjective x
    exact (Ultrafilter.eventually_or.1 (Eventually.of_forall fun j => le_total ‖a j‖ 1)).imp
      (fun h => ⟨a, 1, rfl, h⟩) fun h => ⟨a⁻¹, 1, rfl, h.mono fun j h => by
        simpa using inv_le_one_of_one_le₀ h⟩

theorem exists_limit (W : α → R →ₐ[F] ℂ) (h : ∀ a, ∃ C, ∀ᶠ t in 𝒰, ‖W t a‖ ≤ C) :
    ∃ o, Tendsto W 𝒰 (𝓝 o) := by
  have : ∀ a, ∃ c, Tendsto (fun t => W t a) 𝒰 (𝓝 c) := fun a => by
    obtain ⟨C, hC⟩ := h a
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) C).ultrafilter_le_nhds
      (𝒰.map fun t => W t a) (le_principal_iff.2 (hC.mono fun _ => mem_closedBall_zero_iff.2))
    exact ⟨c, hc⟩
  choose o ho using this
  exact ⟨{ toFun := o
           map_one' := tendsto_nhds_unique (ho 1) (by simp)
           map_mul' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).mul (ho b))
           map_zero' := tendsto_nhds_unique (ho 0) (by simp)
           map_add' := fun a b => tendsto_nhds_unique (ho _) (by simpa using (ho a).add (ho b))
           commutes' := fun c => tendsto_nhds_unique (ho _) (by simp) }, tendsto_iff.2 ho⟩

end

theorem compact [IsProper X.hom] : CompactSpace (sO F ℂ ⟶ X) := by
  refine ⟨isCompact_iff_ultrafilter_le_nhds.2 fun 𝒰 _ => ?_⟩
  obtain ⟨J, _, C, hC⟩ := exists_charts X.hom
  let θ : ∀ j, sO F (C j).R ⟶ X := fun j => Over.homMk (C j).«ι» (C j).comp
  have im : ∀ j, IsOpenImmersion (lf (θ j)) := fun j => (C j).chartIsOpenImmersion
  obtain ⟨j, hj⟩ := (Ultrafilter.eventually_exists_iff (f := 𝒰)
    (P := fun j P => ∃ w, P = tr w ≫ θ j)).1 (.of_forall fun P => by
      obtain ⟨j, hj⟩ := hC (lf P (IsLocalRing.closedPoint ℂ))
      obtain ⟨z, hz⟩ := local_rep _ _ hj
      exact ⟨j, (exists_alg (θ j) hz).imp fun _ h => h.1⟩)
  obtain ⟨-, w₀, -⟩ := hj.exists
  have := Nonempty.intro w₀
  choose! W hW using fun (P : sO F ℂ ⟶ X) (h : ∃ w, P = tr w ≫ θ j) => h
  let z := (gm 𝒰).comp (RingHom.pi fun P => (W P).toRingHom)
  have hz : ∀ a, z a = gm 𝒰 fun P => W P a := fun _ => rfl
  obtain ⟨Q, hQ⟩ := exists_lift X.hom (bd 𝒰) ((z.comp (algebraMap F _)).codRestrict _ fun c =>
    ⟨_, ‖algebraMap F ℂ c‖, hz _, by simp⟩) (sp z ≫ (C j).«ι») (by
      rw [Category.assoc, (C j).comp, ← sp_comp]; rfl)
  obtain ⟨k, hk⟩ := hC (Q (IsLocalRing.closedPoint (bd 𝒰)))
  obtain ⟨u, rfl⟩ := local_rep _ _ hk
  rw [← Category.assoc, ← sp_comp] at hQ
  obtain ⟨f, g, n, h0, h1, h2⟩ := loc (θ k) (θ j) hQ
  have h3 : ∀ᶠ P in 𝒰, W P f ≠ 0 := Ultrafilter.eventually_not.2 fun h => h0 (Germ.coe_eq.2 h)
  obtain ⟨P₀, p0⟩ := h3.exists
  have := (h2 _ p0).nonempty
  choose! V v1 v2 using h2
  obtain ⟨o, ho⟩ := exists_limit 𝒰 (fun P => V (W P)) fun a => by
    obtain ⟨b, D, e, hb⟩ := (u a).2
    have h4 : gm 𝒰 b * z f ^ n a = z (g a) := e ▸ h1 a
    rw [hz, hz, ← map_pow, ← map_mul] at h4
    refine ⟨D, ?_⟩
    filter_upwards [h3, hb, Germ.coe_eq.1 h4] with P p1 p2 p3
    rwa [v2 _ p1, ← p3, Pi.mul_apply, Pi.pow_apply, mul_div_cancel_right₀ _ (pow_ne_zero _ p1)]
  refine ⟨_, trivial, (((cont_tr (θ k)).tendsto o).comp ho).congr' (f₂ := id) ?_⟩
  filter_upwards [hj, h3] with P p1 p2
  exact ((hW P p1).trans (v1 _ p2)).symm

end Five.ComplexPointConvergence
