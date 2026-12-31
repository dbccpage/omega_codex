import Gln.ArtinConjecture.SolubleLayers.Algebra.IwasawaAlgebra.Main
import Gln.ArtinConjecture.SolubleLayers.Algebra.CohenMacaulay.FlatColonIdeals
noncomputable section
namespace ArtinAllFields.Tr.IwasawaLayers
open ArtinSoluble Iwasawa IsLocalRing RingTheory.Sequence TensorProduct

section
variable {A : Type} [CommRing A]
def Reg (I : Ideal A) (a : A) : Prop := ∀ x, a * x ∈ I → x ∈ I
def Seq : Ideal A → List A → Prop
  | _, [] => True
  | I, a :: l => Reg I a ∧ Seq (I ⊔ .span {a}) l

theorem reg_iff {I : Ideal A} {a : A} : IsSMulRegular (A ⧸ I) a ↔ Reg I a := isSMulRegular_quotient_iff_mem_of_smul_mem I a

def quotEquiv (I : Ideal A) (a : A) : QuotSMulTop a (A ⧸ I) ≃ₗ[A] A ⧸ I ⊔ .span {a} :=
  Submodule.quotEquivOfEq _ _ (by
    rw [← Submodule.ideal_span_singleton_smul, ← I.range_mkQ, LinearMap.range_eq_map, ← Submodule.map_smul'']; simp) ≪≫ₗ
    Submodule.quotientQuotientEquivQuotientSup I (Ideal.span {a})

theorem seq_iff {I : Ideal A} {l : List A} : IsWeaklyRegular (A ⧸ I) l ↔ Seq I l := by
  induction l generalizing I with
  | nil => simp [Seq]
  | cons a l ih => rw [isWeaklyRegular_cons_iff, reg_iff, (quotEquiv I a).isWeaklyRegular_congr, ih, Seq]

theorem seq_append {I : Ideal A} {l l' : List A} : Seq I (l ++ l') ↔ Seq I l ∧ Seq (I ⊔ .ofList l) l' := by
  induction l generalizing I with
  | nil => simp [Seq]
  | cons a l ih => simp only [List.cons_append, Seq, ih, Ideal.ofList_cons, sup_assoc, and_assoc]

theorem ofList_ofFn {n : ℕ} (f : Fin n → A) : Ideal.ofList (.ofFn f) = .span (Set.range f) := by simp [Ideal.ofList, Set.range]

theorem Reg.strict [IsNoetherianRing A] {I : Ideal A} {a : A} (h : Reg I a) (J : Ideal A) (n : ℕ) :
    ∃ m : ℕ, ∀ x, a * x ∈ I ⊔ J ^ (n + m) → x ∈ I ⊔ J ^ n := by
  obtain ⟨m, H⟩ := J.exists_pow_inf_eq_pow_smul (I ⊔ Ideal.span {a})
  refine ⟨m, fun x hx => ?_⟩
  obtain ⟨i, hi, y, hy, e⟩ := Submodule.mem_sup.1 hx
  have := (H (n + m) (by omega)).le ⟨by simpa using hy,
    eq_sub_of_add_eq' e ▸ sub_mem (Ideal.mem_sup_right (Ideal.mem_span_singleton.2 (dvd_mul_right ..))) (Ideal.mem_sup_left hi)⟩
  replace : y ∈ J ^ n * (I ⊔ .span {a}) := by rw [Nat.add_sub_cancel] at this; exact Ideal.mul_mono_right inf_le_right this
  rw [Ideal.mul_sup] at this
  obtain ⟨i', hi', _, hz, rfl⟩ := Submodule.mem_sup.1 this
  obtain ⟨z, hz, rfl⟩ := Ideal.mem_mul_span_singleton.1 hz
  exact Submodule.mem_sup.2 ⟨x - z, h _ (by convert add_mem hi (Ideal.mul_le_inf hi').2 using 1; linear_combination -e), z, ‹_›, by ring⟩

theorem mem_of_forall [IsNoetherianRing A] [IsLocalRing A] {I : Ideal A} {x : A} (h : ∀ n : ℕ, x ∈ I ⊔ maximalIdeal A ^ n) : x ∈ I := by
  refine (Submodule.Quotient.mk_eq_zero I).1 (IsHausdorff.haus' (I := maximalIdeal A) _ fun n => SModEq.zero.2 ?_)
  rw [← I.range_mkQ, LinearMap.range_eq_map, ← Submodule.map_smul'']
  exact (Submodule.comap_map_mkQ _ _).ge (by simpa using h n)
end

variable {p : ℕ} {W W' B Γ : Type} [CommRing W] [CommRing W'] [CommRing B] [CommGroup Γ] [TopologicalSpace Γ] {I J : Ideal (Iwasawa W Γ)}

def HasOpenTrivialSubgroup (J : Ideal (Iwasawa W Γ)) : Prop := ∃ U : OpenSubgroup Γ, ∀ g ∈ U, of W g - 1 ∈ J
theorem HasOpenTrivialSubgroup.mono (h : HasOpenTrivialSubgroup I) (le : I ≤ J) : HasOpenTrivialSubgroup J := h.imp fun _ H g m => le (H g m)
theorem HasOpenTrivialSubgroup.map (h : HasOpenTrivialSubgroup I) (ι : W →+* W') : HasOpenTrivialSubgroup (I.map (mapCoeff Γ ι)) :=
  h.imp fun _ H g m => by simpa using Ideal.mem_map_of_mem (mapCoeff Γ ι) (H g m)
theorem map_aug (ι : W →+* W') (L : Set Γ) : (augIdeal W L).map (mapCoeff Γ ι) = augIdeal W' L := by
  simp [augIdeal, Ideal.map_span, Set.image_image]
theorem ofList_aug {r : ℕ} (u : Fin r → Γ) : Ideal.ofList (.ofFn fun i => of W (u i) - 1) = augIdeal W (Set.range u) := by
  rw [ofList_ofFn, augIdeal, ← Set.range_comp]; rfl

variable [IsFiniteZpModule p Γ] [PComplete p W]
include p

theorem of_mem_max [IsLocalRing W] (g : Γ) : of W g - 1 ∈ maximalIdeal _ := maximalIdeal_eq.ge (of_sub_one_mem_adicIdeal _ g)
theorem hasOpenTrivialSubgroup_maximalIdeal_pow [IsLocalRing W] (n : ℕ) : HasOpenTrivialSubgroup (maximalIdeal (Iwasawa W Γ) ^ n) := by
  rw [maximalIdeal_eq]; exact adicCont_univChar Γ _ (PComplete.mem_maximalIdeal p W) n
theorem hasOpenTrivialSubgroup_of_le_radical [IsLocalRing W] [IsNoetherianRing W] (h : maximalIdeal _ ≤ I.radical) : HasOpenTrivialSubgroup I :=
  let ⟨n, le⟩ := Ideal.exists_pow_le_of_le_radical_of_fg h (IsNoetherian.noetherian _); (hasOpenTrivialSubgroup_maximalIdeal_pow n).mono le

theorem HasOpenTrivialSubgroup.dense (h : HasOpenTrivialSubgroup J) (θ : B →+* Iwasawa W Γ) (hW : ∀ w, algebraMap W _ w ∈ θ.range) (hΓ : Dense {g | of W g ∈ θ.range}) (y) :
    ∃ x, y - θ x ∈ J := by
  obtain ⟨U, h⟩ := h
  suffices ∃ x, proj U (θ x) = proj U y from this.imp fun x e => augIdeal_le.2 h ((ker_proj U).le (by simp [e]))
  induction proj U y using Level.induction with
  | add _ _ a b => obtain ⟨a, rfl⟩ := a; obtain ⟨b, rfl⟩ := b; exact ⟨a + b, by simp⟩
  | single g w =>
    obtain ⟨g', ⟨a, ha⟩, m⟩ := hΓ.exists_mem_open (U.isOpen.preimage (continuous_const_mul g⁻¹)) ⟨g, by simp⟩
    obtain ⟨b, hb⟩ := hW w
    exact ⟨b * a, by rw [QuotientGroup.eq.2 (show g⁻¹ * g' ∈ U.toSubgroup from m)]; simp [ha, hb]⟩

theorem HasOpenTrivialSubgroup.ext {F G : Iwasawa W Γ →+* B} (h : HasOpenTrivialSubgroup (RingHom.ker F)) (hW : ∀ w, F (algebraMap W _ w) = G (algebraMap W _ w))
    (hΓ : ∀ g, F (of W g) = G (of W g)) : F = G :=
  ringHom_ext ⊥ (fun n => h.imp fun U H g m => by have := H g m; simp at this; simp [this]) hW hΓ

theorem HasOpenTrivialSubgroup.extend {α : Iwasawa W Γ →+* B} (h : HasOpenTrivialSubgroup (RingHom.ker α)) (ι : W →+* W') (β : W' →+* B) (e : ∀ w, α (algebraMap W _ w) = β (ι w)) :
    ∃ F : Iwasawa W' Γ →+* B, (∀ x, F (mapCoeff Γ ι x) = α x) ∧ ∀ w, F (algebraMap W' _ w) = β w := by
  let F := eval β ⊥ ((Units.map α.toMonoidHom).comp (univChar W Γ)) fun n => h.imp fun U H g m => by have := H g m; simp at this; simp [this]
  exact ⟨F, RingHom.congr_fun (h.ext (G := F.comp (mapCoeff Γ ι)) (by simp [F, e]) (by simp [F])).symm, by simp [F]⟩

variable [PComplete p W'] [Algebra W W']

theorem exists_tensor {R : Type} [CommRing R] [Algebra W R] (φ : W' →ₐ[W] R) (hφ : Function.Surjective φ) {c : ℕ}
    (ker : RingHom.ker φ = .span {(c : W')}) (h : HasOpenTrivialSubgroup (I ⊔ .span {(c : Iwasawa W Γ)})) :
    ∃ F : Iwasawa W' Γ →+* R ⊗[W] (Iwasawa W Γ ⧸ I), (∀ x, F (mapCoeff Γ (algebraMap W W') x) = 1 ⊗ₜ Ideal.Quotient.mk I x) ∧
      (∀ w, F (algebraMap W' _ w) = algebraMap R _ (φ w)) ∧ Function.Surjective F ∧
      RingHom.ker F = I.map (mapCoeff Γ (algebraMap W W')) ⊔ .span {(c : Iwasawa W' Γ)} := by
  have c0 : (c : R ⊗[W] (Iwasawa W Γ ⧸ I)) = 0 := by
    rw [← map_natCast (algebraMap R _), ← map_natCast φ, ker.ge (Ideal.mem_span_singleton_self _), map_zero]
  let α : Iwasawa W Γ →ₐ[W] R ⊗[W] (Iwasawa W Γ ⧸ I) := Algebra.TensorProduct.includeRight.comp (Ideal.Quotient.mkₐ W I)
  have α0 (x) (m : x ∈ I) : α x = 0 := by simp [α, Ideal.Quotient.eq_zero_iff_mem.2 m]
  obtain ⟨F, F1, F2⟩ := HasOpenTrivialSubgroup.extend (α := α.toRingHom) (h.mono (sup_le α0 (by simpa using c0))) (algebraMap W W')
    ((algebraMap R _).comp φ.toRingHom) fun w => (α.commutes w).trans (by simp)
  refine ⟨F, F1, F2, fun x => ?_, le_antisymm ?_ (sup_le (Ideal.map_le_of_le_comap fun x m => (F1 x).trans (α0 x m)) (by simpa using c0))⟩
  · induction x with
    | zero => exact F.range.zero_mem
    | add _ _ a b => exact F.range.add_mem a b
    | tmul r x =>
      obtain ⟨r, rfl⟩ := hφ r; obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
      exact ⟨algebraMap _ _ r * mapCoeff Γ (algebraMap W W') x, by simp [F1, F2, α]⟩
  have o := h.map (algebraMap W W')
  rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, map_natCast] at o
  set K := I.map (mapCoeff Γ (algebraMap W W')) ⊔ .span {(c : Iwasawa W' Γ)}
  obtain ⟨a, ha⟩ : ∃ a : R →ₐ[W] _ ⧸ K, ∀ w, a (φ w) = algebraMap _ _ w :=
    ⟨φ.liftOfSurjective hφ (IsScalarTower.toAlgHom W W' _) (ker.le.trans ((Ideal.span_singleton_le_iff_mem _).2
      ((map_natCast _ c).trans (Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)))))),
      AlgHom.liftOfSurjective_apply _ _ _ _⟩
  obtain ⟨b, hb⟩ : ∃ b : (_ ⧸ I) →ₐ[W] _ ⧸ K, ∀ x, b (Ideal.Quotient.mk I x) = Ideal.Quotient.mk K (mapCoeff Γ (algebraMap W W') x) :=
    ⟨Ideal.quotientMapₐ K ⟨mapCoeff Γ (algebraMap W W'), fun w => mapCoeff_algebraMap ..⟩
      fun x m => Ideal.mem_sup_left (Ideal.mem_map_of_mem _ m), fun _ => rfl⟩
  have : Ideal.Quotient.mk K = (Algebra.TensorProduct.productMap a b).toRingHom.comp F :=
    HasOpenTrivialSubgroup.ext (by rwa [Ideal.mk_ker]) (by simp [F2, ha]) fun g => by
      rw [← mapCoeff_of (algebraMap W W'), RingHom.comp_apply, F1]; simp [α, hb]
  exact fun x m => Ideal.Quotient.eq_zero_iff_mem.1 (by rw [this, RingHom.comp_apply, m, map_zero])

variable [IsLocalRing W] [IsLocalRing W'] [IsNoetherianRing W] [IsNoetherianRing W'] [Module.Flat W W'] [IsLocalHom (algebraMap W W')]

theorem Reg.map {a} (h : Reg I a) : Reg (I.map (mapCoeff Γ (algebraMap W W'))) (mapCoeff Γ (algebraMap W W') a) := by
  set μ := mapCoeff Γ (algebraMap W W')
  obtain ⟨θ, hθ⟩ : ∃ θ : Iwasawa W Γ ⊗[W] W' →+* Iwasawa W' Γ, ∀ x w, θ (x ⊗ₜ w) = μ x * algebraMap _ _ w :=
    ⟨(Algebra.TensorProduct.productMap ⟨μ, fun w => mapCoeff_algebraMap ..⟩ (IsScalarTower.toAlgHom W W' _)).toRingHom, fun _ _ => rfl⟩
  have key {J : Ideal (Iwasawa W Γ)} (o : HasOpenTrivialSubgroup J) (x) : θ x ∈ J.map μ ↔ x ∈ J.map (algebraMap _ (Iwasawa W Γ ⊗[W] W')) := by
    refine ⟨fun m => ?_, fun m => Ideal.map_le_of_le_comap (K := (J.map μ).comap θ) (fun y m => by simpa [hθ] using Ideal.mem_map_of_mem μ m) m⟩
    let π := Ideal.Quotient.mk (J.map (algebraMap _ (Iwasawa W Γ ⊗[W] W')))
    have le : J ≤ RingHom.ker (π.comp (algebraMap _ _)) := fun y m => Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ m)
    obtain ⟨F, F1, F2⟩ := (o.mono le).extend (algebraMap W W') (π.comp Algebra.TensorProduct.includeRight.toRingHom)
      fun w => congrArg π (Algebra.TensorProduct.includeRight.commutes w).symm
    have : F.comp θ = π := Algebra.TensorProduct.ringHom_ext (RingHom.ext fun _ => by simp [hθ, μ, F1]) (RingHom.ext fun _ => by simp [hθ, F2])
    exact Ideal.Quotient.eq_zero_iff_mem.1 ((RingHom.congr_fun this x).symm.trans
      (Ideal.map_le_of_le_comap (K := RingHom.ker F) (fun y m => (F1 y).trans (le m)) m))
  refine fun y hy => mem_of_forall fun n => ?_
  obtain ⟨m, H⟩ := h.strict (maximalIdeal _) n
  have o (n : ℕ) : HasOpenTrivialSubgroup (I ⊔ maximalIdeal _ ^ n) := (hasOpenTrivialSubgroup_maximalIdeal_pow n).mono le_sup_right
  obtain ⟨x, hx⟩ := ((o (n + m)).map (algebraMap W W')).dense θ (fun w => ⟨1 ⊗ₜ w, by simp [hθ]⟩)
    (dense_univ.mono fun g _ => ⟨of W g ⊗ₜ 1, by simp [hθ, μ]⟩) y
  have := (key (o n) x).2 (FlatColon.mem H ((key (o _) _).1 (by
    convert sub_mem (Ideal.map_mono le_sup_left hy) (Ideal.mul_mem_left _ (μ a) hx) using 1; simp [hθ, mul_sub])))
  have := add_mem (Ideal.map_mono (sup_le_sup_left (Ideal.pow_le_pow_right (n.le_add_right m)) I) hx) this
  rw [sub_add_cancel, Ideal.map_sup, Ideal.map_pow] at this
  exact sup_le_sup_left (Ideal.pow_right_mono (map_maximalIdeal_le μ) n) _ this

theorem Seq.map {l} (h : Seq I l) : Seq (I.map (mapCoeff Γ (algebraMap W W'))) (l.map (mapCoeff Γ (algebraMap W W'))) := by
  induction l generalizing I with
  | nil => trivial
  | cons a l ih => exact ⟨h.1.map, by simpa [Ideal.map_sup, Ideal.map_span] using ih h.2⟩

end ArtinAllFields.Tr.IwasawaLayers
