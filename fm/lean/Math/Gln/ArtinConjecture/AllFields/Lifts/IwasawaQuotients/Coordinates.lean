import Gln.ArtinConjecture.AllFields.Monodromy.PointsAndMoments
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Layers.ChangeOfCoefficients
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.Dimension
import Gln.ArtinConjecture.SolubleLayers.Algebra.CompleteLocalRings.Completeness
noncomputable section
namespace ArtinAllFields.GaloisLifts.Cut
open ArtinSoluble Iwasawa IsLocalRing Module Function Ideal
variable {p : ℕ} [Fact p.Prime] {σ W W' B Γ H Δ : Type} [CommRing W] [CommRing W'] [CommRing B] [CommGroup Γ] [TopologicalSpace Γ]
  [CommGroup H] [TopologicalSpace H] [CommGroup Δ] [TopologicalSpace Δ] {I J : Ideal (Iwasawa W Γ)} {X Y : Set Γ} {t : Γ}

def ones (J : Ideal (Iwasawa W Γ)) : Subgroup Γ := ((Ideal.Quotient.mk J).toMonoidHom.comp (of W)).ker

theorem mem_ones : t ∈ ones J ↔ of W t - 1 ∈ J := Ideal.Quotient.eq
theorem div_mem_ones {s : Γ} : s / t ∈ ones J ↔ of W s - of W t ∈ J := (MonoidHom.div_mem_ker_iff _).trans Ideal.Quotient.eq
theorem aug_le : augIdeal W X ≤ J ↔ ∀ t ∈ X, t ∈ ones J := by simp only [augIdeal_le, mem_ones]
theorem ones_mono (h : I ≤ J) : ones I ≤ ones J := fun _ m => mem_ones.2 (h (mem_ones.1 m))

theorem add_pow_mem {J : Ideal B} (hp : ↑p ∈ J) (c : ℕ) (x y : B) : (x + y) ^ p ^ c - y ^ p ^ c ∈ J ↔ x ^ p ^ c ∈ J := by
  obtain ⟨r, e⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) x y c
  rw [← J.add_mem_iff_left (J.mul_mem_right (x * y * r) hp) (a := x ^ p ^ c), e]; ring_nf

theorem pow_mem_ones (hp : ↑p ∈ J) (c : ℕ) : t ^ p ^ c ∈ ones J ↔ (of W t - 1) ^ p ^ c ∈ J := by
  simp [mem_ones, ← add_pow_mem hp c (of W t - 1) 1]

variable (p) in
def Gen (I : Ideal (Iwasawa W Γ)) (X : Set Γ) : Prop := ∀ J, I ≤ J → ↑p ∈ J → (∀ t ∈ X, t ∈ ones J) → ∀ t, t ∈ ones J

theorem Gen.map (h : Gen p I X) (ι : W →+* W') : Gen p (I.map (mapCoeff Γ ι)) X := fun J => by
  simpa [mem_ones, map_le_iff_le_comap] using h (J.comap (mapCoeff Γ ι))

theorem Gen.pow (h : Gen p I X) (le : I ≤ J) (hp : ↑p ∈ J) (c : ℕ) (e : ∀ t ∈ X, t ^ p ^ c ∈ ones J) (t : Γ) : t ^ p ^ c ∈ ones J := by
  have pos := pow_pos (Fact.out : p.Prime).pos c
  let K : Ideal (Iwasawa W Γ) := ⟨⟨⟨{x | x ^ p ^ c ∈ J}, fun {x y} a b => (J.sub_mem_iff_left (x := (x + y) ^ p ^ c) (y := y ^ p ^ c) b).1 ((add_pow_mem hp c x y).2 a)⟩,
    J.pow_mem_of_mem J.zero_mem _ pos⟩, fun a x m => by change (a * x) ^ p ^ c ∈ J; rw [mul_pow]; exact J.mul_mem_left _ m⟩
  have l : J ≤ K := fun x m => show x ^ p ^ c ∈ J from J.pow_mem_of_mem m _ pos
  have k (t : Γ) : t ^ p ^ c ∈ ones J ↔ t ∈ ones K := (pow_mem_ones hp c).trans (mem_ones (J := K)).symm
  exact (k t).2 (h K (le.trans l) (l hp) (fun t m => (k t).1 (e t m)) t)

theorem injective_of_flat {Λ T : Type} [CommRing Λ] [CommRing T] [IsLocalRing B] [IsNoetherianRing B] (a : Λ →+* B) (g : B →+* T)
    (su : Surjective g) (fl : (g.comp a).Flat) (h : RingHom.ker g ≤ ((maximalIdeal B).comap a).map a) : Function.Injective g := by
  algebraize [a, g, g.comp a]
  have e := LinearMap.ker_inf_smul_top_eq_smul_of_flat ((maximalIdeal B).comap a) (IsScalarTower.toAlgHom Λ B T).toLinearMap su
  rw [smul_top_eq_map] at e
  exact (RingHom.injective_iff_ker_eq_bot g).2 <| Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal B) _ (IsNoetherian.noetherian _)
    (fun x m => Submodule.smul_induction_on (e.le ⟨m, h m⟩) (fun r hr y hy => mul_mem_mul (r := a r) hr hy) fun _ _ => add_mem) (maximalIdeal_le_jacobson _)

variable [IsCoef p W] [IsCoef p W'] [IsFiniteZpModule p Γ] [IsFiniteZpModule p H] [IsFiniteZpModule p Δ]

theorem isClosed_ones (J : Ideal (Iwasawa W Γ)) (p) [IsCoef p W] [IsFiniteZpModule p Γ] : IsClosed (ones J : Set Γ) := by
  have := aug_le.1 ((augIdeal_topologicalClosure (A := W) (ones J : Set Γ)).trans_le (aug_le.2 fun _ => id))
  rw [Subgroup.closure_eq] at this
  exact isClosed_of_closure_subset this

theorem max_le (hp : ↑p ∈ J) (h : ∀ t, t ∈ ones J) : maximalIdeal _ ≤ J := by
  rw [Iwasawa.maximalIdeal_eq, IsCoef.maximalIdeal_eq]
  exact sup_le (by simpa [map_span] using hp) (aug_le.2 fun t _ => h t)

theorem Gen.surj [Algebra W B] [IsLocalRing B] [IsAdicComplete (maximalIdeal B) B] (h : Gen p I X) (f : B →ₐ[W] Iwasawa W Γ)
    (loc : (maximalIdeal B).map f ≤ maximalIdeal _) (e : ∀ t ∈ X, of W t ∈ f.range) : Surjective ((Quotient.mkₐ W I).comp f) := by
  have k (x) (r : x ∈ f.range) (m : x ∈ maximalIdeal _) : x ∈ (maximalIdeal B).map f ⊔ I := by
    obtain ⟨x, rfl⟩ := r
    exact mem_sup_left (mem_map_of_mem f fun u => m (u.map f))
  have hp := k p (natCast_mem _ _) (PComplete.mem_maximalIdeal p _)
  have le := max_le hp (h _ le_sup_right hp fun t m => mem_ones.2 (k _ (sub_mem (e t m) (one_mem _)) (Tr.IwasawaLayers.of_mem_max t)))
  have : IsHausdorff ((maximalIdeal B).map ((Ideal.Quotient.mk I).comp f.toRingHom)) (_ ⧸ I) := by
    rw [← map_map]
    exact IsHausdorff.map_algebraMap_iff.2 (.of_isLocalRing ((maximalIdeal B).map f) _ (ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top loc))
  refine surjective_of_mk_map_comp_surjective (I := maximalIdeal B) ((Ideal.Quotient.mk I).comp f.toRingHom) <|
    Ideal.Quotient.mk_surjective.forall.2 <| Ideal.Quotient.mk_surjective.forall.2 fun x => ⟨algebraMap W _ (aug W Γ x), Ideal.Quotient.eq.2 ?_⟩
  rw [← map_map, RingHom.comp_apply, ← map_sub, mem_quotient_iff_mem_sup]
  exact le (by simp [Iwasawa.isUnit_iff])

theorem Gen.surj_push {e : H →ₜ* Γ} (h : Gen p I (.range e)) : Surjective ((Quotient.mkₐ W I).comp (push W e)) :=
  h.surj _ (map_le_iff_le_comap.2 fun x m u => m (isUnit_of_map_unit (push W e) x u)) (Set.forall_mem_range.2 fun x => ⟨_, push_of e x⟩)

theorem Gen.dim_le [Fintype σ] {z : σ → Γ} (h : Gen p I (CommGroup.torsion Γ ∪ .range z)) : ringKrullDim (_ ⧸ I) ≤ (Fintype.card σ + 1 : ℕ) := by
  let y : Option σ → Iwasawa W Γ := Option.rec p fun i => of W (z i) - 1
  have m (i) : y i ∈ I ⊔ span (.range y) := mem_sup_right (subset_span ⟨i, rfl⟩)
  rw [← Fintype.card_option]
  refine CA.dim_quot_le_card (y := y) (Option.rec (PComplete.mem_maximalIdeal p _) fun _ => Tr.IwasawaLayers.of_mem_max _)
    (max_le (le_radical (m none)) (h _ (le_sup_left.trans le_radical) (le_radical (m none)) ?_))
  rintro t (o | ⟨i, rfl⟩)
  · obtain ⟨c, e⟩ := IsFiniteZpModule.exists_pow_eq_one (g := t) o
    exact mem_ones.2 ⟨_, (pow_mem_ones (m none) c).1 (e ▸ one_mem _)⟩
  · exact mem_ones.2 (le_radical (m (some i)))

variable (p) in
structure Pres (I : Ideal (Iwasawa W Γ)) (e : H →ₜ* Γ) (c : H →ₜ* Δ) : Prop where
  gen : Gen p I (.range e)
  mem : ∀ x, push W e x ∈ I ↔ push W c x = 0

variable {e : H →ₜ* Γ} {c : H →ₜ* Δ}

theorem Pres.lift [Algebra W B] (h : Pres p I e c) (F : Iwasawa W H →ₐ[W] B) (k : ∀ x, c x = 1 → F (of W x) = 1) :
    ∃ π : Iwasawa W Γ →ₐ[W] B, (∀ x, π (push W e x) = F x) ∧ RingHom.ker π = I ⊔ (RingHom.ker F).map (push W e) := by
  have le : RingHom.ker (push W c) ≤ RingHom.ker F := by rw [ker_push, augIdeal_le]; intro x m; simp [k x m]
  obtain ⟨π, hπ⟩ : ∃ π : (_ ⧸ I) →ₐ[W] B, ∀ x, π (Ideal.Quotient.mk I (push W e x)) = F x :=
    ⟨_, AlgHom.liftOfSurjective_apply _ h.gen.surj_push F fun x m => le ((h.mem x).1 (Quotient.eq_zero_iff_mem.1 m))⟩
  refine ⟨π.comp (Quotient.mkₐ W I), hπ, le_antisymm (fun x m => ?_) (sup_le (fun x m => by simp [Quotient.eq_zero_iff_mem.2 m])
    (map_le_iff_le_comap.2 fun x m => (hπ x).trans m))⟩
  obtain ⟨y, hy⟩ := h.gen.surj_push (Ideal.Quotient.mk I x)
  rw [← sub_add_cancel x (push W e y)]
  exact Submodule.add_mem_sup (Ideal.Quotient.eq.1 hy.symm) (mem_map_of_mem _ ((hπ y).symm.trans ((congrArg π hy).trans m)))

theorem Pres.exists_hom (h : Pres p I e c) : ∃ π : Iwasawa W Γ →ₐ[W] Iwasawa W Δ, (∀ x, π (push W e x) = push W c x) ∧ RingHom.ker π = I :=
  (h.lift (push W c) (by simp +contextual)).imp fun _ k => ⟨k.1, k.2.trans (sup_eq_left.2 (map_le_iff_le_comap.2 fun x => (h.mem x).2))⟩

theorem Pres.map (h : Pres p I e c) (ι : W →+* W') : Pres p (I.map (mapCoeff Γ ι)) e c := by
  refine ⟨h.gen.map ι, fun x => ⟨fun m => ?_, fun m => ?_⟩⟩
  · obtain ⟨π, hπ, k⟩ := h.exists_hom
    let G := (mapCoeff Δ ι).comp π.toRingHom
    have hp := PComplete.mem_maximalIdeal p (Iwasawa W' Δ)
    have z (x) (m : x ∈ I) : G x = 0 := by simp [G, show π x = 0 from k.ge m]
    have v (x) : G (of W (e x)) = of W' (c x) := by simpa [G] using congrArg (mapCoeff Δ ι) (hπ (of W x))
    have loc (t) : G (of W t) - 1 ∈ maximalIdeal _ := by
      simpa [mem_ones] using h.gen ((maximalIdeal _).comap G) (fun x m => by simp [z x m]) (by simpa using hp)
        (Set.forall_mem_range.2 fun x => by simpa [mem_ones, v] using Tr.IwasawaLayers.of_mem_max (W := W') (c x)) t
    obtain ⟨F, Fa, Fo⟩ := exists_ringHom (algebraMap W' _) _ hp (G.toMonoidHom.comp (of W)) loc
    have a : G = F.comp (mapCoeff Γ ι) := ringHom_ext' _ hp loc (by simp [G, Fa]) (by simp [Fo])
    have b : F.comp (push W' e).toRingHom = (push W' c).toRingHom :=
      ringHom_ext' _ hp (fun x => by simpa [Fo] using loc (e x)) (by simp [Fa]) (by simp [Fo, v])
    exact (RingHom.congr_fun b x).symm.trans ((map_le_iff_le_comap (K := RingHom.ker F)).2 (fun y m => (RingHom.congr_fun a y).symm.trans (z y m)) m)
  · refine (ker_push c).trans_le (c := (I.map (mapCoeff Γ ι)).comap (push W' e)) (augIdeal_le.2 fun y (k : c y = 1) => ?_) m
    simpa using mem_map_of_mem (mapCoeff Γ ι) ((h.mem (of W y - 1)).2 (by simp [k]))

variable [Fintype σ] [DecidableEq σ] {z : σ → Γ} {Z : Subgroup (CommGroup.torsion Γ)}

variable (p) in
abbrev bas (i : σ) : Multiplicative (σ → ℤ_[p]) := .ofAdd (Pi.single i 1)

variable (p) in
def emb (z : σ → Γ) : CommGroup.torsion Γ × Multiplicative (σ → ℤ_[p]) →ₜ* Γ :=
  ⟨(Subgroup.subtype _).coprod (IsFiniteZpModule.exists_lift (p := p) z).choose.toMonoidHom, IsFiniteZpModule.continuous _⟩

@[simp] theorem emb_inl (t) : emb p z (t, 1) = t := (congrArg (t.1 * ·) (map_one (IsFiniteZpModule.exists_lift (p := p) z).choose)).trans (mul_one _)
@[simp] theorem emb_inr (i) : emb p z (1, bas p i) = z i := (one_mul _).trans ((IsFiniteZpModule.exists_lift z).choose_spec i)

theorem all_ones {T : Type} [CommGroup T] (f : T × Multiplicative (σ → ℤ_[p]) →* Γ) (h : ∀ i, f (1, bas p i) ∈ ones J) (x : T × _)
    (m : f (x.1, 1) ∈ ones J) : f x ∈ ones J := by
  rw [← Prod.fst_mul_snd x, map_mul]
  exact mul_mem m (IsFiniteZpModule.apply_mem ⟨f.comp (.inr _ _), IsFiniteZpModule.continuous _⟩ _ (isClosed_ones J p) h x.2)

scoped instance instIsFiniteZpModuleQuotientSubtypeMemSubgroupTorsion_oRD : IsFiniteZpModule p (CommGroup.torsion Γ ⧸ Z) := have := (Set.toFinite (Z : Set (CommGroup.torsion Γ))).isClosed; inferInstance

variable (p σ Z) in
def quo : CommGroup.torsion Γ × Multiplicative (σ → ℤ_[p]) →ₜ* (_ ⧸ Z) × Multiplicative (σ → ℤ_[p]) :=
  ⟨(QuotientGroup.mk' Z).prodMap (.id _), IsFiniteZpModule.continuous _⟩

@[simp] theorem quo_apply (x) : quo p σ Z x = (↑x.1, x.2) := rfl
theorem quo_surj : Surjective (quo p σ Z) := QuotientGroup.mk_surjective.prodMap surjective_id

def FlatOver (I : Ideal (Iwasawa W Γ)) (Z : Subgroup (CommGroup.torsion Γ)) : Prop :=
  ∃ f : MonoidAlgebra ℤ (_ ⧸ Z) →+* _ ⧸ I, f.Flat ∧ ∀ t : CommGroup.torsion Γ, f (.single (QuotientGroup.mk t) 1) = Ideal.Quotient.mk I (of W t.1)

theorem Gen.pres (h : Gen p I (CommGroup.torsion Γ ∪ .range z)) (fl : FlatOver I Z) (dim : ringKrullDim (_ ⧸ I) = (Fintype.card σ + 1 : ℕ)) :
    Pres p I (emb p z) (quo p σ Z) := by
  have gen : Gen p I (.range (emb p z)) := fun J a b m => h J a b <| by
    rintro t (o | ⟨i, rfl⟩)
    exacts [m _ ⟨_, emb_inl ⟨t, o⟩⟩, m _ ⟨_, emb_inr i⟩]
  obtain ⟨f, fl, hf⟩ := fl
  obtain ⟨g, hg⟩ : ∃ g : _ →ₐ[W] _ ⧸ I, ∀ x, g (push W (quo p σ Z) x) = Ideal.Quotient.mk I (push W (emb p z) x) := by
    refine ⟨_, AlgHom.liftOfSurjective_apply _ (push_surjective quo_surj) ((Quotient.mkₐ W I).comp (push W (emb p z)))
      ((ker_push (quo p σ Z)).trans_le (augIdeal_le.2 ?_))⟩
    rintro ⟨t, x⟩ k
    obtain ⟨e, rfl⟩ : (t : _ ⧸ Z) = 1 ∧ x = 1 := Prod.ext_iff.1 k
    simp [← hf, e, ← MonoidAlgebra.one_def]
  have su : Surjective g := fun y => (gen.surj_push y).elim fun x e => ⟨_, (hg x).trans e⟩
  suffices Function.Injective g from ⟨gen, fun x => by rw [← Quotient.eq_zero_iff_mem, ← hg, map_eq_zero_iff _ this]⟩
  let G := (CommGroup.torsion Γ ⧸ Z) × Multiplicative (σ → ℤ_[p])
  obtain ⟨a, ha⟩ : ∃ a : MonoidAlgebra ℤ (_ ⧸ Z) →+* Iwasawa W G, ∀ t, a (.single t 1) = of W (t, 1) :=
    ⟨(MonoidAlgebra.lift ℤ (Iwasawa W G) _ ((of W).comp (.inl _ _))).toRingHom, MonoidAlgebra.lift_of _⟩
  have fa : f = g.toRingHom.comp a := MonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) <| MonoidHom.ext <|
    QuotientGroup.mk_surjective.forall.2 fun t => by simpa [ha, hf] using (hg (of W (t, 1))).symm
  refine injective_of_flat a g.toRingHom su (fa ▸ fl) fun x m => ?_
  have d : Gen p (⊥ : Ideal (Iwasawa W G)) (CommGroup.torsion G ∪ .range fun i : σ => (1, bas p i)) := fun J _ _ k t =>
    all_ones (.id G) (fun i => k _ (.inr ⟨i, rfl⟩)) t (k _ (.inl ((isOfFinOrder_of_finite _).prod_mk .one)))
  have np : ¬ IsPrimitive x := fun P => by
    have := (ringKrullDim_succ_le_of_surjective g.toRingHom su P.mem_nonZeroDivisors m).trans ((RingEquiv.quotientBot (Iwasawa W G)).ringKrullDim.ge.trans d.dim_le)
    rw [dim, ← Nat.cast_add_one, Nat.cast_le] at this
    omega
  let s := ContinuousMonoidHom.snd (_ ⧸ Z) (Multiplicative (σ → ℤ_[p]))
  subst G
  rw [isPrimitive_iff s (fun t (e : t.2 = 1) => (isOfFinOrder_of_finite t.1).prod_mk (b := t.2) (e ▸ .one)), not_not, ← RingHom.mem_ker,
    ker_mapCoeff _ (IsNoetherian.noetherian _), ker_residue, IsCoef.maximalIdeal_eq, map_span, Set.image_singleton, mem_span_singleton] at np
  obtain ⟨y, e⟩ := (push_surjective (A := W) (φ := s) Prod.snd_surjective).exists.1 np
  have k (x) (r : x ∈ a.range) (m : x ∈ maximalIdeal _) : x ∈ ((maximalIdeal _).comap a).map a := by
    obtain ⟨x, rfl⟩ := r; exact mem_map_of_mem a m
  rw [← sub_add_cancel x (p * y)]
  refine add_mem ((ker_push s).trans_le (augIdeal_le.2 ?_) (by simp [e])) (mul_mem_right _ _ (k p (natCast_mem _ _) (PComplete.mem_maximalIdeal p _)))
  rintro ⟨t, u⟩ (rfl : u = 1)
  exact k _ (sub_mem ⟨_, ha t⟩ (one_mem _)) (Tr.IwasawaLayers.of_mem_max _)

variable (h : Pres p I (emb p z) (quo p σ Z))
include h

theorem Pres.exists_iso : ∃ π : Iwasawa W Γ →ₐ[W] Iwasawa W ((_ ⧸ Z) × Multiplicative (σ → ℤ_[p])), Surjective π ∧ RingHom.ker π = I ∧
    (∀ t : CommGroup.torsion Γ, π (of W t.1) = of W (↑t, 1)) ∧ ∀ i, π (of W (z i)) = of W (1, bas p i) := by
  obtain ⟨π, e, k⟩ := h.exists_hom
  exact ⟨π, (push_surjective quo_surj).forall.2 fun x => ⟨_, e x⟩, k, fun t => by simpa using e (of W (t, 1)), fun i => by simpa using e (of W (1, bas p i))⟩

theorem Pres.exists_groupRing (Y : Subgroup Γ) (hY : Y ≤ CommGroup.torsion Γ) :
    ∃ q : Iwasawa W Γ →ₐ[W] MonoidAlgebra W (_ ⧸ Z ⊔ Y.subgroupOf _), Surjective q ∧ (∀ t : CommGroup.torsion Γ, q (of W t.1) = .single ↑t 1) ∧
      ∀ J, RingHom.ker q ≤ J ↔ I ≤ J ∧ Y ≤ ones J ∧ ∀ i, z i ∈ ones J := by
  let φ := (QuotientGroup.mk' (Z ⊔ Y.subgroupOf _)).comp (.fst _ (Multiplicative (σ → ℤ_[p])))
  have kφ (x) : φ x = 1 ↔ x.1 ∈ Z ⊔ Y.subgroupOf _ := QuotientGroup.eq_one_iff _
  have o : IsOpen (SetLike.coe φ.ker) := (isOpen_discrete (SetLike.coe (QuotientGroup.mk' (Z ⊔ Y.subgroupOf _)).ker)).preimage continuous_fst
  have k : RingHom.ker (toGroupRing W φ o) = augIdeal W φ.ker := Eq.trans (b := RingHom.ker (proj ⟨_, o⟩)) (Ideal.ext fun x =>
    map_eq_zero_iff (MonoidAlgebra.mapDomainAlgHom W W _) (MonoidAlgebra.mapDomain_injective (QuotientGroup.kerLift_injective φ))) (ker_proj ⟨_, o⟩)
  obtain ⟨q, e, kq⟩ := h.lift (toGroupRing W φ o) fun x e => by
    rw [toGroupRing_of, (kφ x).2 (Subgroup.mem_sup_left ((QuotientGroup.eq_one_iff _).1 (congrArg Prod.fst e)))]; rfl
  have v (t : CommGroup.torsion Γ) : q (of W t.1) = .single ↑t 1 := by simpa [toGroupRing_of, φ] using e (of W (t, 1))
  refine ⟨q, fun y => ?_, v, fun J => ?_⟩
  · exact MonoidAlgebra.induction_on (motive := (· ∈ q.range)) y (QuotientGroup.mk_surjective.forall.2 fun t => ⟨_, v t⟩) (fun _ _ => add_mem)
      fun _ _ m => q.range.smul_mem m _
  simp only [kq, k, sup_le_iff, map_le_iff_le_comap, augIdeal_le, mem_comap, map_sub, push_of, map_one, ← mem_ones, SetLike.mem_coe, MonoidHom.mem_ker, kφ]
  refine and_congr_right fun le => ⟨fun m => ⟨fun t y => ?_, fun i => ?_⟩, fun m x hx => all_ones (emb p z).toMonoidHom (by simpa using m.2) x ?_⟩
  · simpa using m (⟨t, hY y⟩, 1) (Subgroup.mem_sup_right y)
  · simpa using m (1, bas p i) (one_mem _)
  · have : Z ⊔ Y.subgroupOf _ ≤ (ones J).subgroupOf _ := sup_le (fun t k => mem_ones.2 <| le <| by
      have := (h.mem (of W (t, 1) - 1)).2 (by simp [(QuotientGroup.eq_one_iff _).2 k, Prod.mk_one_one])
      simpa using this) fun _ k => m.1 k
    simpa using Subgroup.mem_subgroupOf.1 (this hx)

end ArtinAllFields.GaloisLifts.Cut
