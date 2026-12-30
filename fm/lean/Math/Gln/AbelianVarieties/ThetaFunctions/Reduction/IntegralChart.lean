import Gln.AbelianVarieties.ThetaFunctions.Reduction.ActionOnPoints
import Gln.AbelianVarieties.ThetaFunctions.Reduction.ValuativeLift
import Gln.AbelianVarieties.ThetaFunctions.Reduction.Lipschitz

namespace Five.ValuativeLift

open CategoryTheory AlgebraicGeometry MonObj Filter ArithmeticLemmas Algebra.TensorProduct
open scoped TensorProduct
variable {M : Fld} {A : AbVar M} (C : Chart A.X.hom)

def Rep (P : A.Pts (algebraMap M Qb)) (w : C.R →ₐ[M] Qb) : Prop :=
  P.left = sp (w : C.R →+* Qb) ≫ C.ι

variable {C} {P P' : A.Pts (algebraMap M Qb)} {w w' : C.R →ₐ[M] Qb}

theorem exists_alg {z : C.R →+* Qb} (h : P.left = sp z ≫ C.ι) :
    ∃ w, Rep C P w ∧ ∀ a, w a = z a := by
  have h1 : sp (z.comp (algebraMap M C.R)) = sp (algebraMap M Qb) := by
    rw [sp_comp, ← C.comp, ← Category.assoc, ← h]
    exact Over.w P
  exact ⟨⟨z, RingHom.congr_fun (specMap_inj₄ h1)⟩, h, fun _ => rfl⟩

theorem Rep.unique (h : Rep C P w) (h' : Rep C P w') : w = w' :=
  AlgHom.coe_ringHom_injective (rep_unique C.ι (h.symm.trans h'))

theorem Rep.eq (h : Rep C P w) (h' : Rep C P' w') (e : ∀ l, w (C.x l) = w' (C.x l)) : P = P' := by
  obtain rfl : w = w' := AlgHom.ext_of_adjoin_eq_top C.gen (by rintro _ ⟨l, rfl⟩; exact e l)
  exact Over.OverMorphism.ext (h.trans h'.symm)

theorem Rep.act (h : Rep C P w) (ψ : Fix (Set.range (algebraMap M Qb))) :
    ∃ w', Rep C (ActionOnPoints.act A ψ P) w' ∧ ∀ a, w' a = ψ.1 (w a) :=
  exists_alg (P := ActionOnPoints.act A ψ P) (z := (ψ.1 : Qb →+* Qb).comp (w : C.R →+* Qb)) (by
    rw [sp_comp, Category.assoc, ← show P.left = _ from h]
    rfl)

theorem exists_origin {J : Type} (C : J → Chart A.X.hom) (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) :
    ∃ (j : J) (ε : (C j).R →+* M), η[A.X].left = sp ε ≫ (C j).ι := by
  obtain ⟨j, hj⟩ := h (η[A.X].left (IsLocalRing.closedPoint M))
  exact ⟨j, local_rep (C j).ι _ hj⟩

theorem exists_diff (C C₀ : Chart A.X.hom) {ε : C₀.R →+* M} (hε : η[A.X].left = sp ε ≫ C₀.ι) :
    ∃ (f : C.R ⊗[M] C.R) (g : C₀.R → C.R ⊗[M] C.R) (k : C₀.R → ℕ),
      (∀ w : C.R →ₐ[M] Qb, productMap w w f = 1) ∧ ∀ P P' w w', Rep C P w → Rep C P' w' →
        productMap w w' f ≠ 0 → ∃ u, Rep C₀ (P / P') u ∧
          ∀ a, u a * productMap w w' (f ^ k a) = productMap w w' (g a) := by
  let pt : ∀ {S : Type} [CommRing S] [Algebra M S], (C.R →ₐ[M] S) →
      (Over.mk (sp (algebraMap M S)) ⟶ A.X) := fun φ =>
    Over.homMk (sp φ.toRingHom ≫ C.ι) (by
      rw [Category.assoc, C.comp, ← sp_comp]
      exact congrArg sp φ.comp_algebraMap)
  let tr : ∀ {S T : Type} [CommRing S] [Algebra M S] [CommRing T] [Algebra M T], (S →ₐ[M] T) →
      (Over.mk (sp (algebraMap M T)) ⟶ Over.mk (sp (algebraMap M S))) := fun φ =>
    Over.homMk (sp φ.toRingHom) ((sp_comp _ _).symm.trans (congrArg sp φ.comp_algebraMap))
  have e1 : ∀ {T : Type} [CommRing T] [Algebra M T] (φ : C.R ⊗[M] C.R →ₐ[M] T),
      sp φ.toRingHom ≫ (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left =
        (pt (φ.comp includeLeft) / pt (φ.comp includeRight)).left := fun φ => by
    have k : ∀ ρ : C.R →ₐ[M] C.R ⊗[M] C.R, tr φ ≫ pt ρ = pt (φ.comp ρ) := fun ρ =>
      Over.OverMorphism.ext ((Category.assoc _ _ _).symm.trans
        (congrArg (· ≫ C.ι) (sp_comp ρ.toRingHom φ.toRingHom).symm))
    rw [← k, ← k, ← GrpObj.comp_div]
    rfl
  generalize (pt (S := C.R ⊗[M] C.R) includeLeft / pt includeRight).left = d at e1
  obtain ⟨f, h1, h2⟩ := exists_one (T := C.R) («μ» := (lmul' M (S := C.R)).toRingHom)
    (fun a => ⟨a ⊗ₜ 1, by simp⟩) (C₀.ι.isOpenEmbedding.isOpen_range.preimage d.continuous)
    fun q => by
      have := e1 (lmul' M)
      rw [lmul'_comp_includeLeft, lmul'_comp_includeRight, div_self', Hom.one_def, Over.comp_left,
        hε, ← Category.assoc] at this
      exact ⟨_, (congrArg (· q) this).symm⟩
  obtain ⟨g, k, h3⟩ := away C₀.ι d f h2
  refine ⟨f, g, k, fun w => ?_, fun P P' w w' hw hw' h0 => ?_⟩
  · have : productMap w w = w.comp (lmul' M) := by ext <;> simp
    rw [this]
    exact (congrArg w h1).trans (map_one w)
  · obtain ⟨z, h4, h5⟩ := h3 Qb (productMap w w').toRingHom h0
    rw [e1, productMap_left, productMap_right, show pt w = P from Over.OverMorphism.ext hw.symm,
      show pt w' = P' from Over.OverMorphism.ext hw'.symm] at h4
    obtain ⟨u, h6, h7⟩ := exists_alg h4
    exact ⟨u, h6, fun a => by rw [h7, map_pow]; exact h5 a⟩

theorem rep_one {C₀ : Chart A.X.hom} {ε : C₀.R →+* M} (hε : η[A.X].left = sp ε ≫ C₀.ι) :
    ∃ o, Rep C₀ 1 o ∧ ∀ a, o a = algebraMap M Qb (ε a) :=
  exists_alg (P := 1) (C := C₀) (z := (algebraMap M Qb).comp ε) (by
    rw [sp_comp, Category.assoc, ← hε]
    rfl)

variable [NumberField M]

theorem integral_chart {J : Type} [Finite J] (C : J → Chart A.X.hom)
    (h : ∀ y, ∃ j, y ∈ Set.range (C j).ι) : ForAlmostAllPrimes fun _ _ e => ∀ P : A.Pts (algebraMap M Qb),
      ∃ j w, Rep (C j) P w ∧ ∀ l, ‖e (w ((C j).x l))‖ ≤ 1 := by
  by_contra H
  simp only [ForAlmostAllPrimes, eventually_atTop, not_exists, not_forall] at H
  choose m hm p hp hmp e P hP using H
  choose i hi using fun n => h ((P n).left (IsLocalRing.closedPoint Qb))
  obtain ⟨i₀, h0⟩ : ∃ i₀, ∀ᶠ n in hyperfilter ℕ, i n = i₀ := by
    simpa [Filter.Eventually] using (Ultrafilter.finite_biUnion_mem_iff (f := hyperfilter ℕ) (is := Set.univ)
      (s := fun j => {n | i n = j}) Set.finite_univ).1 (univ_mem' fun n => by simp)
  obtain ⟨n₀, hn₀⟩ := h0.exists
  have h1 : ∀ n, ∃ w : (C i₀).R →ₐ[M] Qb, i n = i₀ → Rep (C i₀) (P n) w := fun n => by
    by_cases k : i n = i₀
    · obtain ⟨z, hz⟩ := local_rep (C i₀).ι (P n).left (k ▸ hi n)
      exact (exists_alg hz).imp fun w hw _ => hw.1
    · obtain ⟨z, hz⟩ := local_rep (C i₀).ι (P n₀).left (hn₀ ▸ hi n₀)
      exact (exists_alg hz).imp fun w _ k' => (k k').elim
  choose w hw using h1
  let z : (C i₀).R →+* Germ (hyperfilter ℕ : Filter ℕ) Qb :=
    (Germ.coeRingHom _).comp (RingHom.pi fun n => (w n : (C i₀).R →+* Qb))
  have hz : ∀ a, z a = ((fun n => w n a : ℕ → Qb) : Germ _ Qb) := fun _ => rfl
  let O : ValuationSubring (Germ (hyperfilter ℕ : Filter ℕ) Qb) :=
    { carrier := {y | ∃ v : ℕ → Qb, (v : Germ _ Qb) = y ∧ ∀ᶠ n in hyperfilter ℕ, ‖e n (v n)‖ ≤ 1}
      one_mem' := ⟨1, rfl, .of_forall fun n => by simp⟩
      zero_mem' := ⟨0, rfl, .of_forall fun n => by simp⟩
      mul_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a * b, rfl, (ha.and hb).mono fun n k => by simpa using mul_le' k.1 k.2⟩
      add_mem' := by
        rintro _ _ ⟨a, rfl, ha⟩ ⟨b, rfl, hb⟩
        exact ⟨a + b, rfl, (ha.and hb).mono fun n k => by simpa using add_le k.1 k.2⟩
      neg_mem' := by
        rintro _ ⟨a, rfl, ha⟩
        exact ⟨-a, rfl, ha.mono fun n k => by simpa using k⟩
      mem_or_inv_mem' := fun y => by
        induction y using Germ.inductionOn with | h a => ?_
        refine (Ultrafilter.em (hyperfilter ℕ) fun n => ‖e n (a n)‖ ≤ 1).imp
          (fun k => ⟨a, rfl, k⟩) fun k => ⟨a⁻¹, rfl, k.mono fun n k => ?_⟩
        simpa using inv_le_one_of_one_le₀ (not_le.1 k).le }
  have h2 : ∀ c : M, (z.comp (algebraMap M _)) c ∈ O := fun c => by
    refine ⟨_, (hz _).symm, ?_⟩
    obtain ⟨b, hb⟩ := eventually_atTop.1 (forAlmostAllPrimes_norm_le_one c)
    refine ((eventually_ge_atTop b).filter_mono Nat.hyperfilter_le_atTop).mono fun n hn => ?_
    rw [AlgHom.commutes]
    exact hb _ (hn.trans (hm n)) _ (hmp n) _
  obtain ⟨Q, hQ⟩ := exists_lift A.X.hom O ((z.comp (algebraMap M _)).codRestrict O h2)
    (sp z ≫ (C i₀).ι) (by rw [Category.assoc, (C i₀).comp, ← sp_comp]; rfl)
  obtain ⟨j, hj⟩ := h (Q (IsLocalRing.closedPoint O))
  obtain ⟨v, hv⟩ := local_rep (C j).ι Q hj
  rw [hv, ← Category.assoc, ← sp_comp] at hQ
  obtain ⟨f, h3, h4⟩ := exists_basic
    ((C j).ι.isOpenEmbedding.isOpen_range.preimage (C i₀).ι.continuous)
    (q := PrimeSpectrum.comap z (IsLocalRing.closedPoint _))
    ⟨_, (congrArg (· (IsLocalRing.closedPoint _)) hQ).symm⟩
  obtain ⟨g, k, h5⟩ := away (C j).ι (C i₀).ι f h4
  have h6 : z f ≠ 0 := fun k => h3 (by
    change z f ∈ IsLocalRing.maximalIdeal _
    rw [k]
    exact zero_mem _)
  obtain ⟨v', h7, h8⟩ := h5 _ z h6
  obtain rfl := rep_unique _ (hQ.symm.trans h7)
  choose y y1 y2 using fun l => (v ((C j).x l)).2
  have h9 : ∀ l, ∀ᶠ n in hyperfilter ℕ, y l n * w n f ^ k ((C j).x l) = w n (g ((C j).x l)) :=
    fun l => Germ.coe_eq.1 ((congrArg (· * z f ^ k ((C j).x l)) (y1 l)).trans (h8 ((C j).x l)))
  have h10 : ∀ᶠ n in hyperfilter ℕ, w n f ≠ 0 :=
    Ultrafilter.eventually_not.2 fun k => h6 (Germ.coe_eq.2 k)
  obtain ⟨n, ⟨k1, k2⟩, k3, k4⟩ :=
    ((h0.and h10).and ((eventually_all.2 h9).and (eventually_all.2 y2))).exists
  obtain ⟨u, k5, k6⟩ := h5 Qb (w n : (C i₀).R →+* Qb) k2
  obtain ⟨u', k7, k8⟩ := exists_alg ((hw n k1).trans k5)
  refine hP n j u' ⟨k7, fun l => ?_⟩
  rw [k8, mul_right_cancel₀ (pow_ne_zero _ k2) ((k6 _).trans (k3 l).symm)]
  exact k4 l

end Five.ValuativeLift
