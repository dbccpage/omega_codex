import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.SpecialisationOverTrait
import Gln.Functoriality.SmallRank.EtaleCohomology.DworkFamilyAllRanks.PowerSumsAndVanishing
import Gln.Functoriality.SmallRank.EtaleCohomology.PicardLefschetz.AffineLineHomotopy
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice

def AbstractPicardLefschetz : Prop := ∀ (l : ℕ) [Fact l.Prime] (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K],
  IsUnit (l : O) → ∀ (X XK Xs : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp O), IsProj f →
  ∀ (fK : XK ⟶ Sp K) (ι : XK ⟶ X), IsPullback ι fK f (specMapOfRingHom₂ (algebraMap O K)) →
  ∀ (fs : Xs ⟶ Sp (IsLocalRing.ResidueField O)) (is : Xs ⟶ X), IsPullback is fs f (specMapOfRingHom₂ (IsLocalRing.residue O)) →
  ∀ (S : Finset X) (U : X.Opens), (U : Set X) = (↑S : Set X)ᶜ → Smooth (U.ι ≫ f) →
  (∀ V : X.Opens, U ≤ V → IsQuasiCompactSeparated V.toScheme) →
  ∀ (ιU : XK ⟶ U.toScheme), ιU ≫ U.ι = ι → IsPullback ιU fK (U.ι ≫ f) (specMapOfRingHom₂ (algebraMap O K)) →
  ∀ r : ℕ,
  (∀ (k : ℕ) (Λ : Type) [CommRing Λ] [Coef Λ l k] (x : X), x ∈ S → ∀ (V : X.Opens) (hUV : U ≤ V),
    (V : Set X) = ((↑S : Set X) \ {x})ᶜ → ∃ c : EtaleHypercohomology (done Λ U.toScheme) (r : ℤ),
      ∀ a : EtaleHypercohomology (done Λ U.toScheme) (r : ℤ), ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ V.toScheme) (r : ℤ)),
        a = lam • c + puL Λ (X.homOfLE hUV) (r : ℤ) b) →
  ∀ (H : Type) [CommGroup H] [Finite H] (act : H → (X ⟶ X)) (actK : H → (XK ⟶ XK)),
  (∀ h, act h ≫ f = f) → (∀ h, actK h ≫ ι = ι ≫ act h) → (∀ h h', act (h * h') = act h' ≫ act h) →
  act 1 = 𝟙 X → (∀ h, ∀ x ∈ S, (act h).base x ∈ S) → (∀ x ∈ S, ∀ y ∈ S, ∃ h, (act h).base x = y) →
  ∀ (α : X ⟶ X) (β : XK ⟶ XK), is ≫ α = is → β ≫ ι = ι ≫ α →
  ∃ W : Submodule (Ql l) (V l XK r),
    (∀ w ∈ W, pb l β r w = w) ∧
    (∀ (γ : X ⟶ X) (γK : XK ⟶ XK), γK ≫ ι = ι ≫ γ → ∀ w ∈ W, pb l γK r w ∈ W) ∧
    ∀ (ψ : H →* (Ql l)ˣ) (E : Submodule (Ql l) (V l XK r)),
      (∀ v ∈ E, ∀ h, pb l (actK h) r v = (ψ h : Ql l) • v) →
      Module.finrank (Ql l) E ≤ Module.finrank (Ql l) ↥(W ⊓ E) + 1

def AbstractPicardLefschetzUnipotent : Prop := ∀ (l : ℕ) [Fact l.Prime] (O K : Type) [CommRing O] [Field K] [Algebra O K] [Trait O K],
  IsUnit (l : O) → ∀ (X XK Xs : SmallScheme₂) [IsQuasiCompactSeparated X] (f : X ⟶ Sp O), IsProj f →
  ∀ (fK : XK ⟶ Sp K) (ι : XK ⟶ X), IsPullback ι fK f (specMapOfRingHom₂ (algebraMap O K)) →
  ∀ (fs : Xs ⟶ Sp (IsLocalRing.ResidueField O)) (is : Xs ⟶ X), IsPullback is fs f (specMapOfRingHom₂ (IsLocalRing.residue O)) →
  ∀ (S : Finset X) (U : X.Opens), (U : Set X) = (↑S : Set X)ᶜ → Smooth (U.ι ≫ f) →
  (∀ V : X.Opens, U ≤ V → IsQuasiCompactSeparated V.toScheme) →
  ∀ (ιU : XK ⟶ U.toScheme), ιU ≫ U.ι = ι → IsPullback ιU fK (U.ι ≫ f) (specMapOfRingHom₂ (algebraMap O K)) →
  ∀ r : ℕ,
  (∀ (k : ℕ) (Λ : Type) [CommRing Λ] [Coef Λ l k] (x : X), x ∈ S → ∀ (V : X.Opens) (hUV : U ≤ V),
    (V : Set X) = ((↑S : Set X) \ {x})ᶜ → ∃ c : EtaleHypercohomology (done Λ U.toScheme) (r : ℤ),
      ∀ a : EtaleHypercohomology (done Λ U.toScheme) (r : ℤ), ∃ (lam : Λ) (b : EtaleHypercohomology (done Λ V.toScheme) (r : ℤ)),
        a = lam • c + puL Λ (X.homOfLE hUV) (r : ℤ) b) →
  ∀ (H : Type) [CommGroup H] [Finite H] (act : H → (X ⟶ X)) (actK : H → (XK ⟶ XK)),
  (∀ h, act h ≫ f = f) → (∀ h, actK h ≫ ι = ι ≫ act h) → (∀ h h', act (h * h') = act h' ≫ act h) →
  act 1 = 𝟙 X → (∀ h, ∀ x ∈ S, (act h).base x ∈ S) → (∀ x ∈ S, ∀ y ∈ S, ∃ h, (act h).base x = y) →
  ∀ (α : X ⟶ X) (β : XK ⟶ XK), is ≫ α = is → β ≫ ι = ι ≫ α →
  ∀ (αU : U.toScheme ⟶ U.toScheme), αU ≫ U.ι = U.ι ≫ α →
  (∀ (k : ℕ) (Λ : Type) [CommRing Λ] [Coef Λ l k] (x : X), x ∈ S → ∀ (V : X.Opens) (hUV : U ≤ V),
    (V : Set X) = ((↑S : Set X) \ {x})ᶜ → ∀ a : EtaleHypercohomology (done Λ U.toScheme) (r : ℤ),
      ∃ b : EtaleHypercohomology (done Λ V.toScheme) (r : ℤ), puL Λ αU (r : ℤ) a - a = puL Λ (X.homOfLE hUV) (r : ℤ) b) →
  ∃ W : Submodule (Ql l) (V l XK r),
    (∀ w ∈ W, pb l β r w = w) ∧
    (∀ (γ : X ⟶ X) (γK : XK ⟶ XK), γK ≫ ι = ι ≫ γ → ∀ w ∈ W, pb l γK r w ∈ W) ∧
    (∀ (ψ : H →* (Ql l)ˣ) (E : Submodule (Ql l) (V l XK r)),
      (∀ v ∈ E, ∀ h, pb l (actK h) r v = (ψ h : Ql l) • v) →
      Module.finrank (Ql l) E ≤ Module.finrank (Ql l) ↥(W ⊓ E) + 1) ∧
    ∀ v : V l XK r, pb l β r v - v ∈ W

end DworkFamily.DworkPicardLefschetz
end
end
section

open TensorProduct
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂

section flat
variable {R S M : Type*} [CommRing R] [CommRing S] [Algebra R S] [AddCommGroup M] [Module R M]

theorem baseChange_apply_mem_baseChange {P : Type*} [AddCommGroup P] [Module R P] (f : P →ₗ[R] M) (C : Submodule R M)
    (h : ∀ p, f p ∈ C) (w : S ⊗[R] P) : f.baseChange S w ∈ C.baseChange S := by
  induction w using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact zero_mem _
  | tmul s p => exact Submodule.tmul_mem_baseChange_of_mem s (h p)
  | add x y hx hy => rw [map_add]; exact add_mem hx hy

theorem submodule_baseChange_mono {C D : Submodule R M} (h : C ≤ D) : C.baseChange S ≤ D.baseChange S := by
  rintro _ ⟨w, rfl⟩
  exact baseChange_apply_mem_baseChange C.subtype D (fun p => h p.2) w

theorem mkQ_baseChange_eq_zero_of_mem (B : Submodule R M) (v : S ⊗[R] M) (hv : v ∈ B.baseChange S) :
    B.mkQ.baseChange S v = 0 := by
  obtain ⟨w, rfl⟩ := hv
  induction w using TensorProduct.induction_on with
  | zero => simp
  | tmul s p =>
    have : B.mkQ (p : M) = 0 := (Submodule.Quotient.mk_eq_zero B).2 p.2
    simp only [Submodule.subtype_apply, LinearMap.baseChange_tmul, this, TensorProduct.tmul_zero]
  | add x y hx hy => simp only [map_add, hx, hy, add_zero]

theorem baseChange_inf_le_of_flat [Module.Flat R S] (A B : Submodule R M) :
    A.baseChange S ⊓ B.baseChange S ≤ (A ⊓ B).baseChange S := by
  rintro v ⟨⟨w, rfl⟩, hB⟩
  let π : A →ₗ[R] M ⧸ B := B.mkQ ∘ₗ A.subtype
  have h0 : π.baseChange S w = 0 := by
    have := mkQ_baseChange_eq_zero_of_mem B _ hB
    rw [← this, LinearMap.baseChange_comp]; rfl
  have h1 : w ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor S S π) := h0
  rw [Module.Flat.ker_lTensor_eq] at h1
  obtain ⟨w', rfl⟩ := h1
  have := baseChange_apply_mem_baseChange (S := S) (A.subtype ∘ₗ (LinearMap.ker π).subtype) (A ⊓ B)
    (fun p => ⟨p.1.2, by
      have : π p.1 = 0 := p.2
      exact (Submodule.Quotient.mk_eq_zero B).1 this⟩) w'
  rw [LinearMap.baseChange_comp] at this
  exact this
end flat

section corank
variable {F V : Type*} [Field F] [AddCommGroup V] [Module F V]

theorem quot_rank (G : Set V) (hG : Submodule.span F G = ⊤) (W₀ : Submodule F V)
    (h : ∀ a ∈ G, ∀ b ∈ G, (∃ c : F, b - c • a ∈ W₀) ∨ (∃ c : F, a - c • b ∈ W₀)) :
    ∃ g : V, ∀ v, ∃ c : F, v - c • g ∈ W₀ := by
  by_cases h0 : ∀ a ∈ G, a ∈ W₀
  · refine ⟨0, fun v => ⟨0, ?_⟩⟩
    have : v ∈ Submodule.span F G := hG ▸ Submodule.mem_top
    have : v ∈ W₀ := (Submodule.span_le.2 h0) this
    simpa using this
  · push Not at h0
    obtain ⟨g, hg, hgW⟩ := h0
    refine ⟨g, fun v => ?_⟩
    have hv : v ∈ Submodule.span F G := hG ▸ Submodule.mem_top
    induction hv using Submodule.span_induction with
    | mem a ha =>
      rcases h g hg a ha with ⟨c, hc⟩ | ⟨c, hc⟩
      · exact ⟨c, hc⟩
      · have hc0 : c ≠ 0 := fun e => hgW (by simpa [e] using hc)
        refine ⟨c⁻¹, ?_⟩
        have := W₀.smul_mem (-c⁻¹) hc
        have e : a - c⁻¹ • g = -c⁻¹ • (g - c • a) := by
          rw [smul_sub, smul_smul]
          simp [hc0, sub_eq_add_neg, add_comm]
        rwa [e]
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨c, hc⟩ := hx; obtain ⟨d, hd⟩ := hy
      refine ⟨c + d, ?_⟩
      have : x + y - (c + d) • g = (x - c • g) + (y - d • g) := by rw [add_smul]; abel
      rw [this]; exact add_mem hc hd
    | smul a x _ hx =>
      obtain ⟨c, hc⟩ := hx
      refine ⟨a * c, ?_⟩
      have : a • x - (a * c) • g = a • (x - c • g) := by rw [smul_sub, smul_smul]
      rw [this]; exact W₀.smul_mem a hc

theorem corank (W₀ : Submodule F V) (g : V) (hg : ∀ v, ∃ c : F, v - c • g ∈ W₀) (E : Submodule F V) :
    Module.finrank F E ≤ Module.finrank F ↥(W₀ ⊓ E) + 1 := by
  by_cases hE : FiniteDimensional F E
  swap
  · rw [Module.finrank_of_not_finite hE]; exact Nat.zero_le _
  let q : E →ₗ[F] V ⧸ W₀ := W₀.mkQ ∘ₗ E.subtype
  have hr : LinearMap.range q ≤ Submodule.span F {W₀.mkQ g} := by
    rintro _ ⟨e, rfl⟩
    obtain ⟨c, hc⟩ := hg e
    refine Submodule.mem_span_singleton.2 ⟨c, ?_⟩
    have : W₀.mkQ ((e : V) - c • g) = 0 := (Submodule.Quotient.mk_eq_zero W₀).2 hc
    rw [map_sub, map_smul, sub_eq_zero] at this
    exact this.symm
  have h1 : Module.finrank F (LinearMap.range q) ≤ 1 :=
    (Submodule.finrank_mono hr).trans ((finrank_span_le_card _).trans (by rw [Set.toFinset_card]; exact Fintype.card_le_one_iff_subsingleton.2 (Set.subsingleton_coe _ |>.2 Set.subsingleton_singleton)))
  have h2 := LinearMap.finrank_range_add_finrank_ker q
  have h3 : Module.finrank F (LinearMap.ker q) ≤ Module.finrank F ↥(W₀ ⊓ E) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict (W₀ ⊓ E)
      (E.subtype ∘ₗ (LinearMap.ker q).subtype) fun p => ⟨?_, p.1.2⟩) ?_
    · have : q p.1 = 0 := p.2
      exact (Submodule.Quotient.mk_eq_zero W₀).1 this
    · intro a b hab
      have : ((a : E) : V) = ((b : E) : V) := congrArg (fun z : ↥(W₀ ⊓ E) => (z : V)) hab
      exact Subtype.ext (Subtype.ext this)
  omega
end corank

section padic
variable {l : ℕ} [Fact l.Prime]

theorem closed_of_mod (m : ℕ) (A : Set ℤ_[l])
    (h : ∀ ν ν' : ℤ_[l], PadicInt.toZModPow m ν = PadicInt.toZModPow m ν' → ν ∈ A → ν' ∈ A) : IsClosed A := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro ν hν
  have hpos : (0 : ℝ) < (l : ℝ) ^ (-(m : ℤ)) :=
    zpow_pos (Nat.cast_pos.2 (Fact.out : l.Prime).pos) _
  refine Filter.mem_of_superset (Metric.closedBall_mem_nhds ν hpos) fun ν' hν' hA => hν (h ν' ν ?_ hA)
  rw [mem_closedBall_iff_norm, PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, sub_eq_zero] at hν'
  exact hν'

theorem nest (P : ℕ → ℤ_[l] → Prop) (hdec : ∀ m ν, P (m + 1) ν → P m ν)
    (hcl : ∀ m ν ν', PadicInt.toZModPow m ν = PadicInt.toZModPow m ν' → P m ν → P m ν')
    (hne : ∀ m, ∃ ν, P m ν) : ∃ ν, ∀ m, P m ν := by
  obtain ⟨ν, hν⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (fun m => {ν | P m ν})
    (fun m ν h => hdec m ν h) hne (closed_of_mod 0 _ (hcl 0)).isCompact (fun m => closed_of_mod m _ (hcl m))
  exact ⟨ν, fun m => Set.mem_iInter.1 hν m⟩

end padic

section tower
variable (R Q F T : Type*) [CommRing R] [CommRing Q] [Field F] [Algebra R Q] [Algebra Q F] [AddCommGroup T] [Module R T]

def gn (t : T) : F ⊗[Q] (Q ⊗[R] T) := (1 : F) ⊗ₜ[Q] ((1 : Q) ⊗ₜ[R] t)
variable {T}
def IteratedBaseChangeSpan (N : Submodule R T) : Submodule F (F ⊗[Q] (Q ⊗[R] T)) := (N.baseChange Q).baseChange F

theorem gn_mem_iteratedBaseChangeSpan {N : Submodule R T} {t : T} (h : t ∈ N) : gn R Q F T t ∈ IteratedBaseChangeSpan R Q F N :=
  Submodule.tmul_mem_baseChange_of_mem _ (Submodule.tmul_mem_baseChange_of_mem _ h)

theorem picardLefschetz_auxMap_add (a b : T) : gn R Q F T (a + b) = gn R Q F T a + gn R Q F T b := by
  simp only [gn, TensorProduct.tmul_add]

theorem gn_map_smul (c : R) (t : T) : gn R Q F T (c • t) = (algebraMap Q F (algebraMap R Q c)) • gn R Q F T t := by
  have h : (1 : Q) ⊗ₜ[R] (c • t) = (algebraMap R Q c) • ((1 : Q) ⊗ₜ[R] t) := by
    rw [TensorProduct.tmul_smul, algebraMap_smul]
  simp only [gn]
  rw [h, TensorProduct.tmul_smul]
  exact (algebraMap_smul F (algebraMap R Q c) _).symm

theorem Ws_le_span_image_gn (N : Submodule R T) : IteratedBaseChangeSpan R Q F N ≤ Submodule.span F (gn R Q F T '' N) := by
  rw [IteratedBaseChangeSpan, Submodule.baseChange_eq_span, Submodule.span_le]
  rintro _ ⟨y, hy, rfl⟩
  rw [SetLike.mem_coe, Submodule.baseChange_eq_span] at hy
  induction hy using Submodule.span_induction with
  | mem y h =>
    obtain ⟨t, ht, rfl⟩ := h
    exact Submodule.subset_span ⟨t, ht, rfl⟩
  | zero => simp
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    have : TensorProduct.mk Q F (Q ⊗[R] T) 1 (a • x) = (algebraMap Q F a) • TensorProduct.mk Q F (Q ⊗[R] T) 1 x := by
      rw [map_smul, algebraMap_smul]
    rw [this]; exact Submodule.smul_mem _ _ hx

theorem map_mem_Ws_of_forall_gn {T' : Type*} [AddCommGroup T'] [Module R T'] (L : F ⊗[Q] (Q ⊗[R] T) →ₗ[F] F ⊗[Q] (Q ⊗[R] T'))
    (N : Submodule R T) (N' : Submodule R T') (h : ∀ t ∈ N, L (gn R Q F T t) ∈ IteratedBaseChangeSpan R Q F N')
    (v : F ⊗[Q] (Q ⊗[R] T)) (hv : v ∈ IteratedBaseChangeSpan R Q F N) : L v ∈ IteratedBaseChangeSpan R Q F N' := by
  have hv' := Ws_le_span_image_gn R Q F N hv
  clear hv
  induction hv' using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨t, ht, rfl⟩ := hy
    exact h t ht
  | zero => rw [map_zero]; exact zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx

theorem span_range_gn_eq_top : Submodule.span F (Set.range (gn R Q F T)) = ⊤ := by
  rw [eq_top_iff]
  rintro v -
  induction v using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem hx hy
  | tmul a y =>
    induction y using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => rw [TensorProduct.tmul_add]; exact add_mem hx hy
    | tmul q t =>
      have : a ⊗ₜ[Q] (q ⊗ₜ[R] t) = (a * algebraMap Q F q) • gn R Q F T t := by
        simp only [gn, TensorProduct.smul_tmul', smul_eq_mul, mul_one]
        rw [mul_comm a, ← Algebra.smul_def, TensorProduct.smul_tmul]
        simp [TensorProduct.smul_tmul']
      rw [this]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨t, rfl⟩)

theorem Ws_inf_le_of_flat [Module.Flat R Q] [Module.Flat Q F] (A B : Submodule R T) :
    IteratedBaseChangeSpan R Q F A ⊓ IteratedBaseChangeSpan R Q F B ≤ IteratedBaseChangeSpan R Q F (A ⊓ B) := by
  have h1 := baseChange_inf_le_of_flat (R := Q) (S := F) (A.baseChange Q) (B.baseChange Q)
  exact h1.trans (submodule_baseChange_mono (baseChange_inf_le_of_flat (R := R) (S := Q) A B))
theorem mem_Ws_inf_of_flat [Module.Flat R Q] [Module.Flat Q F] (A B : Submodule R T) (v : F ⊗[Q] (Q ⊗[R] T))
    (ha : v ∈ IteratedBaseChangeSpan R Q F A) (hb : v ∈ IteratedBaseChangeSpan R Q F B) : v ∈ IteratedBaseChangeSpan R Q F (A ⊓ B) :=
  Ws_inf_le_of_flat R Q F A B ⟨ha, hb⟩
end tower

end DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
variable {l : ℕ} [Fact l.Prime]

theorem pc {X Y Z : SmallScheme₂} (f : X ⟶ Y) (g : Y ⟶ Z) (n r : ℕ) (x : TorsionEtaleCohomology l Z n r) :
    ConstantSheafCohomology.pull (f ≫ g) (Zn l n) r x = ConstantSheafCohomology.pull f (Zn l n) r (ConstantSheafCohomology.pull g (Zn l n) r x) := by
  rw [ConstantSheafCohomology.pull_comp]; rfl

def ClassesPulledBackLevelwise {Xk Y : SmallScheme₂} (g : Xk ⟶ Y) (r : ℕ) : Submodule ℤ_[l] (IntegralAdicCohomology l Xk r) where
  carrier := {t | ∀ n, ∃ b : TorsionEtaleCohomology l Y n r, ConstantSheafCohomology.pull g (Zn l n) r b = t.1 n}
  add_mem' {a b} ha hb n := by
    obtain ⟨x, hx⟩ := ha n
    obtain ⟨y, hy⟩ := hb n
    exact ⟨x + y, by rw [map_add, hx, hy]; rfl⟩
  zero_mem' n := ⟨0, by rw [map_zero]; rfl⟩
  smul_mem' c a ha n := by
    obtain ⟨x, hx⟩ := ha n
    exact ⟨c • x, by rw [map_smul, hx]; rfl⟩

theorem mem_classesPulledBackLevelwise_iff {Xk Y : SmallScheme₂} {g : Xk ⟶ Y} {r : ℕ} {t : IntegralAdicCohomology l Xk r} :
    t ∈ ClassesPulledBackLevelwise g r ↔ ∀ n, ∃ b : TorsionEtaleCohomology l Y n r, ConstantSheafCohomology.pull g (Zn l n) r b = t.1 n := Iff.rfl

theorem adicPullback_mem_NS {Xk Xk' Y Y' : SmallScheme₂} (gk : Xk' ⟶ Xk) (g : Xk ⟶ Y) (g' : Xk' ⟶ Y') (c : Y' ⟶ Y)
    (e : gk ≫ g = g' ≫ c) (r : ℕ) (t : IntegralAdicCohomology l Xk r) (ht : t ∈ ClassesPulledBackLevelwise g r) : adicPullback (l := l) gk r t ∈ ClassesPulledBackLevelwise g' r := by
  intro n
  obtain ⟨b, hb⟩ := ht n
  refine ⟨ConstantSheafCohomology.pull c (Zn l n) r b, ?_⟩
  rw [IntegralAdicCohomology.pull_apply, ← pc, ← e, pc, hb]

theorem mvH {X U₁ U₂ U : SmallScheme₂} (j₁ : U₁ ⟶ X) (j₂ : U₂ ⟶ X) [IsOpenImmersion j₁] [IsOpenImmersion j₂]
    (k₁ : U ⟶ U₁) (k₂ : U ⟶ U₂) [IsOpenImmersion k₁] (T : U ⟶ X) (e₁ : k₁ ≫ j₁ = T) (e₂ : k₂ ≫ j₂ = T)
    (hcov : ∀ x : X, x ∉ Set.range j₁ → x ∈ Set.range j₂)
    (hint : ∀ y : U₁, j₁ y ∈ Set.range j₂ → y ∈ Set.range k₁) (n r : ℕ) (a : TorsionEtaleCohomology l U n r)
    (b₁ : TorsionEtaleCohomology l U₁ n r) (b₂ : TorsionEtaleCohomology l U₂ n r) (h₁ : ConstantSheafCohomology.pull k₁ (Zn l n) r b₁ = a) (h₂ : ConstantSheafCohomology.pull k₂ (Zn l n) r b₂ = a) :
    ∃ c : TorsionEtaleCohomology l X n r, ConstantSheafCohomology.pull T (Zn l n) r c = a := by
  obtain ⟨c, hc⟩ := MayerVietorisVanishing.mv_core (Λ := ZMod (l ^ n)) j₁ j₂ k₁ k₂ T e₁ e₂ hcov hint r (levelCohomologyEquiv U n r a) (levelCohomologyEquiv U₁ n r b₁)
    (levelCohomologyEquiv U₂ n r b₂) (by rw [← levelCohomologyEquiv_pull, h₁]) (by rw [← levelCohomologyEquiv_pull, h₂])
  refine ⟨(levelCohomologyEquiv X n r).symm c, (levelCohomologyEquiv U n r).injective ?_⟩
  rw [levelCohomologyEquiv_pull, AddEquiv.apply_symm_apply, hc]

theorem cyc_lev {Xk U Y : SmallScheme₂} (ιU : Xk ⟶ U) (h : U ⟶ Y) (n r : ℕ)
    (hU : Function.Bijective (ConstantSheafCohomology.pull ιU (Zn l n) r))
    (hc : 0 < n → ∃ c : EtaleHypercohomology (done (ZMod (l ^ n)) U) (r : ℤ), ∀ a : EtaleHypercohomology (done (ZMod (l ^ n)) U) (r : ℤ),
      ∃ (lam : ZMod (l ^ n)) (b : EtaleHypercohomology (done (ZMod (l ^ n)) Y) (r : ℤ)), a = lam • c + puL _ h (r : ℤ) b) :
    ∃ c : TorsionEtaleCohomology l Xk n r, ∀ a : TorsionEtaleCohomology l Xk n r, ∃ (ν : ℤ_[l]) (d : TorsionEtaleCohomology l Y n r),
      a = ν • c + ConstantSheafCohomology.pull (ιU ≫ h) (Zn l n) r d := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := TorsionEtaleCohomology.sub_zero (l := l) (X := Xk) r
    exact ⟨0, fun a => ⟨0, 0, Subsingleton.elim _ _⟩⟩
  obtain ⟨c, hc⟩ := hc hn
  refine ⟨ConstantSheafCohomology.pull ιU (Zn l n) r ((levelCohomologyEquiv U n r).symm c), fun a => ?_⟩
  obtain ⟨a', rfl⟩ := hU.2 a
  obtain ⟨lam, b, hb⟩ := hc (levelCohomologyEquiv U n r a')
  obtain ⟨ν, rfl⟩ := (ZMod.ringHom_surjective (PadicInt.toZModPow n : ℤ_[l] →+* ZMod (l ^ n))) lam
  refine ⟨ν, (levelCohomologyEquiv Y n r).symm b, ?_⟩
  have e : a' = ν • (levelCohomologyEquiv U n r).symm c + ConstantSheafCohomology.pull h (Zn l n) r ((levelCohomologyEquiv Y n r).symm b) := by
    apply (levelCohomologyEquiv U n r).injective
    rw [map_add, levelCohomologyEquiv_smul, levelCohomologyEquiv_pull, AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply, hb]
  conv_lhs => rw [e]
  rw [map_add, map_smul, pc]

theorem smul_congr' {X : SmallScheme₂} (n r : ℕ) (ν ν' : ℤ_[l]) (h : PadicInt.toZModPow n ν = PadicInt.toZModPow n ν')
    (x : TorsionEtaleCohomology l X n r) : ν • x = ν' • x := by
  have : ν - ν' ∈ RingHom.ker (PadicInt.toZModPow n : ℤ_[l] →+* ZMod (l ^ n)) := by
    rw [RingHom.mem_ker, map_sub, h, sub_self]
  rw [PadicInt.ker_toZModPow, Ideal.mem_span_singleton] at this
  obtain ⟨z, hz⟩ := this
  rw [← sub_eq_zero, ← sub_smul, hz, mul_comm, mul_smul, TorsionEtaleCohomology.pow_smul, smul_zero]

section dich
variable {Xk Y : SmallScheme₂} (g : Xk ⟶ Y) (r : ℕ)
def CombinationPulledBackAtLevel (x y : IntegralAdicCohomology l Xk r) (m : ℕ) (ν : ℤ_[l]) : Prop :=
  ∃ d : TorsionEtaleCohomology l Y m r, ConstantSheafCohomology.pull g (Zn l m) r d = ν • x.1 m + y.1 m

theorem Pr_of_le (x y : IntegralAdicCohomology l Xk r) {m n : ℕ} (h : m ≤ n) (ν : ℤ_[l]) (hp : CombinationPulledBackAtLevel g r x y n ν) : CombinationPulledBackAtLevel g r x y m ν := by
  obtain ⟨d, hd⟩ := hp
  refine ⟨red Y h r d, ?_⟩
  have := ConstantSheafCohomology.pull_map g (Zn.r h) r d
  change ConstantSheafCohomology.pull g (Zn l m) r (red Y h r d) = _ at this
  rw [this]
  change red Xk h r (ConstantSheafCohomology.pull g (Zn l n) r d) = _
  rw [hd, map_add, map_smul, x.2 n m h, y.2 n m h]

theorem exists_smul_add_mem_NS_of_forall_Pr (x y : IntegralAdicCohomology l Xk r) (hne : ∀ m, ∃ ν, CombinationPulledBackAtLevel g r x y m ν) : ∃ ν : ℤ_[l], ν • x + y ∈ ClassesPulledBackLevelwise g r := by
  obtain ⟨ν, hν⟩ := nest (CombinationPulledBackAtLevel g r x y) (fun m ν => Pr_of_le g r x y (Nat.le_succ m) ν)
    (fun m ν ν' e ⟨d, hd⟩ => ⟨d, by rw [hd, smul_congr' m r ν ν' e]⟩) hne
  exact ⟨ν, fun n => hν n⟩

theorem smul_add_mem_pulledBack_or (hc : ∀ n, ∃ c : TorsionEtaleCohomology l Xk n r, ∀ a : TorsionEtaleCohomology l Xk n r, ∃ (ν : ℤ_[l]) (d : TorsionEtaleCohomology l Y n r),
      a = ν • c + ConstantSheafCohomology.pull g (Zn l n) r d) (a b : IntegralAdicCohomology l Xk r) :
    (∃ ν : ℤ_[l], ν • a + b ∈ ClassesPulledBackLevelwise g r) ∨ (∃ ν : ℤ_[l], ν • b + a ∈ ClassesPulledBackLevelwise g r) := by
  by_cases h : ∀ m, ∃ ν, CombinationPulledBackAtLevel g r a b m ν
  · exact Or.inl (exists_smul_add_mem_NS_of_forall_Pr g r a b h)
  push Not at h
  obtain ⟨m₀, hm₀⟩ := h
  refine Or.inr (exists_smul_add_mem_NS_of_forall_Pr g r b a fun m => ?_)
  obtain ⟨c, hc⟩ := hc (max m m₀)
  obtain ⟨lam, p, hp⟩ := hc (a.1 (max m m₀))
  obtain ⟨mu, q, hq⟩ := hc (b.1 (max m m₀))
  obtain ⟨ν, e | e⟩ := ValuationRing.cond lam mu
  · exfalso
    refine hm₀ (-ν) (Pr_of_le g r a b (le_max_right m m₀) (-ν) ⟨q - ν • p, ?_⟩)
    rw [map_sub, map_smul, hp, hq, ← e, neg_smul, smul_add, smul_smul, mul_comm ν lam]
    abel
  · refine ⟨-ν, Pr_of_le g r b a (le_max_left m m₀) (-ν) ⟨p - ν • q, ?_⟩⟩
    rw [map_sub, map_smul, hp, hq, ← e, neg_smul, smul_add, smul_smul, mul_comm ν mu]
    abel
end dich

end DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
variable {l : ℕ} [Fact l.Prime]

theorem pts_closed {X : SmallScheme₂} (S : Finset X) (hS : IsClosed (S : Set X)) {H : Type} [CommGroup H] [Finite H]
    (act : H → (X ⟶ X)) (hm : ∀ h h', act (h * h') = act h' ≫ act h) (h1 : act 1 = 𝟙 X)
    (htr : ∀ x ∈ S, ∀ y ∈ S, ∃ h, (act h).base x = y) (x : X) (hx : x ∈ S) : IsClosed ({x} : Set X) := by
  have hsub : closure ({x} : Set X) ⊆ S := closure_minimal (Set.singleton_subset_iff.2 hx) hS
  suffices h : closure ({x} : Set X) ⊆ {x} by
    rw [← closure_eq_iff_isClosed]
    exact subset_antisymm h subset_closure
  intro y hy
  have hxy : x ⤳ y := specializes_iff_mem_closure.2 hy
  obtain ⟨h, rfl⟩ := htr x hx y (hsub hy)
  have hc : ∀ k, Continuous fun z => (act k).base z := fun k => (act k).continuous
  let p : ℕ → X := fun k => (act (h ^ k)).base x
  have hp1 : p 1 = (act h).base x := by simp [p]
  have hps : ∀ k, p k ⤳ p (k + 1) := fun k => by
    have := hxy.map (hc (h ^ k))
    have e : p (k + 1) = (act (h ^ k)).base ((act h).base x) := by
      simp only [p]
      rw [pow_succ, hm]
      simp
    rw [e]
    exact this
  have hch : ∀ k, p 1 ⤳ p (k + 1) := fun k => by
    induction k with
    | zero => exact specializes_rfl
    | succ k ih => exact ih.trans (hps _)
  have hm0 := orderOf_pos h
  have hpm : p (orderOf h) = x := by
    simp only [p]
    rw [pow_orderOf_eq_one, h1]
    rfl
  obtain ⟨k, hk⟩ : ∃ k, orderOf h = k + 1 := ⟨orderOf h - 1, by omega⟩
  have := hch k
  rw [← hk, hpm, hp1] at this
  exact Set.mem_singleton_iff.2 (hxy.antisymm this).symm.eq

theorem homOfLE_apply_val {X : SmallScheme₂} {A B : X.Opens} (h : A ≤ B) (q : A.toScheme) : (X.homOfLE h q).1 = q.1 := by
  have := Scheme.Hom.comp_apply (X.homOfLE h) B.ι q
  rw [Scheme.homOfLE_ι] at this
  exact this.symm

theorem mem_range_homOfLE_iff {X : SmallScheme₂} {A B : X.Opens} (h : A ≤ B) (p : B.toScheme) :
    p ∈ Set.range (X.homOfLE h) ↔ p.1 ∈ A := by
  constructor
  · rintro ⟨q, rfl⟩
    rw [homOfLE_apply_val]; exact q.2
  · intro hp
    exact ⟨⟨p.1, hp⟩, Subtype.ext (homOfLE_apply_val h _)⟩

theorem open_compl {X : SmallScheme₂} (S : Finset X) (hcl : ∀ x ∈ S, IsClosed ({x} : Set X)) (T : Set X) :
    IsOpen ((S : Set X) \ T)ᶜ := by
  rw [isOpen_compl_iff, ← Set.biUnion_of_singleton ((S : Set X) \ T)]
  exact Set.Finite.isClosed_biUnion (S.finite_toSet.subset Set.sdiff_subset) fun x hx => hcl x hx.1

theorem mv_ind {X : SmallScheme₂} (S : Finset X) (U : X.Opens) (hS : (U : Set X) = (S : Set X)ᶜ)
    (hcl : ∀ x ∈ S, IsClosed ({x} : Set X)) (n r : ℕ) (a : TorsionEtaleCohomology l U.toScheme n r)
    (hext : ∀ x ∈ S, ∀ (V : X.Opens) (hUV : U ≤ V), (V : Set X) = ((S : Set X) \ {x})ᶜ →
      ∃ b : TorsionEtaleCohomology l V.toScheme n r, ConstantSheafCohomology.pull (X.homOfLE hUV) (Zn l n) r b = a) :
    ∃ c : TorsionEtaleCohomology l X n r, ConstantSheafCohomology.pull U.ι (Zn l n) r c = a := by
  classical
  have hU : ∀ p, p ∈ U ↔ p ∉ S := fun p => by
    have := Set.ext_iff.1 hS p
    simpa using this
  have key : ∀ T : Finset X, T ⊆ S → ∀ (V : X.Opens) (hUV : U ≤ V), (V : Set X) = ((S : Set X) \ (T : Set X))ᶜ →
      ∃ b : TorsionEtaleCohomology l V.toScheme n r, ConstantSheafCohomology.pull (X.homOfLE hUV) (Zn l n) r b = a := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _ V hUV hV
      obtain rfl : U = V := SetLike.coe_injective (by rw [hS, hV]; simp)
      exact ⟨a, by rw [Scheme.homOfLE_rfl, ConstantSheafCohomology.pull_id]; rfl⟩
    | insert x T hx ih =>
      intro hT V hUV hV
      have hxS : x ∈ S := hT (Finset.mem_insert_self x T)
      have hVm : ∀ p, p ∈ V ↔ (p ∈ S → p = x ∨ p ∈ T) := fun p => by
        have := Set.ext_iff.1 hV p
        simp at this
        rw [this]
        tauto
      let V₁ : X.Opens := ⟨_, open_compl S hcl (T : Set X)⟩
      let V₂ : X.Opens := ⟨_, open_compl S hcl {x}⟩
      have h1m : ∀ p, p ∈ V₁ ↔ (p ∈ S → p ∈ T) := fun p => by
        change p ∈ ((S : Set X) \ (T : Set X))ᶜ ↔ _
        simp
      have h2m : ∀ p, p ∈ V₂ ↔ (p ∈ S → p = x) := fun p => by
        change p ∈ ((S : Set X) \ {x})ᶜ ↔ _
        simp
      have u1 : U ≤ V₁ := fun p hp => (h1m p).2 fun h => absurd h ((hU p).1 hp)
      have u2 : U ≤ V₂ := fun p hp => (h2m p).2 fun h => absurd h ((hU p).1 hp)
      have j1 : V₁ ≤ V := fun p hp => (hVm p).2 fun h => Or.inr ((h1m p).1 hp h)
      have j2 : V₂ ≤ V := fun p hp => (hVm p).2 fun h => Or.inl ((h2m p).1 hp h)
      obtain ⟨b₁, hb₁⟩ := ih (fun y hy => hT (Finset.mem_insert_of_mem hy)) V₁ u1 rfl
      obtain ⟨b₂, hb₂⟩ := hext x hxS V₂ u2 rfl
      refine mvH (X.homOfLE j1) (X.homOfLE j2) (X.homOfLE u1) (X.homOfLE u2) (X.homOfLE hUV)
        (Scheme.homOfLE_homOfLE _ _ _) (Scheme.homOfLE_homOfLE _ _ _) ?_ ?_ n r a b₁ b₂ hb₁ hb₂
      · intro p hp
        rw [mem_range_homOfLE_iff] at hp ⊢
        refine (h2m _).2 fun hpS => ?_
        rcases (hVm _).1 p.2 hpS with h | h
        · exact h
        · exact absurd ((h1m _).2 fun _ => h) hp
      · intro y hy
        rw [mem_range_homOfLE_iff, homOfLE_apply_val] at hy
        rw [mem_range_homOfLE_iff]
        refine (hU _).2 fun hyS => ?_
        have e1 := (h1m _).1 y.2 hyS
        have e2 := (h2m _).1 hy hyS
        exact hx (e2 ▸ e1)
  obtain ⟨b, hb⟩ := key S subset_rfl ⊤ le_top (by simp)
  refine ⟨ConstantSheafCohomology.pull X.topIso.inv (Zn l n) r b, ?_⟩
  rw [← hb, ← Scheme.homOfLE_ι X (le_top : U ≤ ⊤), pc, ← pc (⊤ : X.Opens).ι X.topIso.inv, Scheme.ι_toIso_inv, ConstantSheafCohomology.pull_id]
  rfl

end DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
open DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
variable {l : ℕ} [Fact l.Prime]

def EllAdicSpan {X : SmallScheme₂} {r : ℕ} (N : Submodule ℤ_[l] (IntegralAdicCohomology l X r)) : Submodule (Ql l) (V l X r) :=
  IteratedBaseChangeSpan ℤ_[l] ℚ_[l] (Ql l) N
def gv {X : SmallScheme₂} {r : ℕ} (t : IntegralAdicCohomology l X r) : V l X r := gn ℤ_[l] ℚ_[l] (Ql l) (IntegralAdicCohomology l X r) t

theorem pb_gv_eq_gv_adicPullback {X Y : SmallScheme₂} (f : X ⟶ Y) (r : ℕ) (t : IntegralAdicCohomology l Y r) : pb l f r (gv t) = gv (adicPullback (l := l) f r t) := rfl

theorem gv_mem_ellAdicSpan {X : SmallScheme₂} {r : ℕ} {N : Submodule ℤ_[l] (IntegralAdicCohomology l X r)} {t : IntegralAdicCohomology l X r} (h : t ∈ N) : gv t ∈ EllAdicSpan N :=
  gn_mem_iteratedBaseChangeSpan _ _ _ h

theorem gv_map_add {X : SmallScheme₂} {r : ℕ} (a b : IntegralAdicCohomology l X r) : gv (a + b) = gv a + gv b := picardLefschetz_auxMap_add _ _ _ a b

def sc (c : ℤ_[l]) : Ql l := algebraMap ℚ_[l] (Ql l) (algebraMap ℤ_[l] ℚ_[l] c)

theorem gv_map_smul {X : SmallScheme₂} {r : ℕ} (c : ℤ_[l]) (t : IntegralAdicCohomology l X r) : gv (c • t) = sc c • gv t := gn_map_smul _ _ _ c t

theorem picardLefschetz_towerMap_sub {X : SmallScheme₂} {r : ℕ} (a b : IntegralAdicCohomology l X r) : gv (a - b) = gv a - gv b := by
  have := gv_map_add (a - b) b
  rw [sub_add_cancel] at this
  rw [this, add_sub_cancel_right]

theorem span_range_gv (X : SmallScheme₂) (r : ℕ) : Submodule.span (Ql l) (Set.range (gv (l := l) (X := X) (r := r))) = ⊤ :=
  span_range_gn_eq_top ℤ_[l] ℚ_[l] (Ql l) (T := IntegralAdicCohomology l X r)

theorem mem_WV_top (X : SmallScheme₂) (r : ℕ) (v : V l X r) : v ∈ EllAdicSpan (⊤ : Submodule ℤ_[l] (IntegralAdicCohomology l X r)) := by
  have hv : v ∈ Submodule.span (Ql l) (Set.range (gv (l := l) (X := X) (r := r))) := by
    rw [span_range_gv]; trivial
  refine (Submodule.span_le.2 ?_) hv
  rintro _ ⟨t, rfl⟩
  exact gv_mem_ellAdicSpan trivial

theorem eq_zero_of_mem_WV_bot {X : SmallScheme₂} {r : ℕ} (v : V l X r) (h : v ∈ EllAdicSpan (⊥ : Submodule ℤ_[l] (IntegralAdicCohomology l X r))) : v = 0 := by
  have e : EllAdicSpan (⊥ : Submodule ℤ_[l] (IntegralAdicCohomology l X r)) = ⊥ := by
    unfold EllAdicSpan IteratedBaseChangeSpan
    rw [Submodule.baseChange_bot, Submodule.baseChange_bot]
    rfl
  rw [e] at h
  exact h

theorem map_mem_WV_of_forall_gv {X Y : SmallScheme₂} {r : ℕ} (L : V l Y r →ₗ[Ql l] V l X r) (N : Submodule ℤ_[l] (IntegralAdicCohomology l Y r))
    (N' : Submodule ℤ_[l] (IntegralAdicCohomology l X r)) (h : ∀ t ∈ N, L (gv t) ∈ EllAdicSpan N') (v : V l Y r) (hv : v ∈ EllAdicSpan N) : L v ∈ EllAdicSpan N' :=
  map_mem_Ws_of_forall_gn ℤ_[l] ℚ_[l] (Ql l) L N N' h v hv

instance instFlatPadicIntPadic : Module.Flat ℤ_[l] ℚ_[l] := IsLocalization.flat ℚ_[l] (nonZeroDivisors ℤ_[l])
instance : Module.Flat ℚ_[l] (Ql l) := Module.Flat.of_free

set_option maxHeartbeats 1000000 in
theorem mem_WV_inf {X : SmallScheme₂} {r : ℕ} (A B : Submodule ℤ_[l] (IntegralAdicCohomology l X r)) (v : V l X r) (ha : v ∈ EllAdicSpan A) (hb : v ∈ EllAdicSpan B) :
    v ∈ EllAdicSpan (A ⊓ B) :=
  mem_Ws_inf_of_flat ℤ_[l] ℚ_[l] (Ql l) A B v ha hb

theorem mem_WV_of_le {X : SmallScheme₂} {r : ℕ} {A B : Submodule ℤ_[l] (IntegralAdicCohomology l X r)} (h : A ≤ B) (v : V l X r) (ha : v ∈ EllAdicSpan A) :
    v ∈ EllAdicSpan B :=
  submodule_baseChange_mono (submodule_baseChange_mono h) ha

theorem mem_WV_finset_inf {X : SmallScheme₂} {r : ℕ} {ι : Type*} (T : Finset ι) (N : ι → Submodule ℤ_[l] (IntegralAdicCohomology l X r)) (v : V l X r)
    (h : ∀ y ∈ T, v ∈ EllAdicSpan (N y)) : v ∈ EllAdicSpan (T.inf N) := by
  classical
  induction T using Finset.induction_on with
  | empty => simpa using mem_WV_top X r v
  | insert x T _ ih =>
    rw [Finset.inf_insert]
    exact mem_WV_inf _ _ v (h x (Finset.mem_insert_self x T)) (ih fun y hy => h y (Finset.mem_insert_of_mem hy))

theorem sc_inv_mem {X : SmallScheme₂} {r : ℕ} (W₀ : Submodule (Ql l) (V l X r)) (u : (Ql l)ˣ) (v : V l X r)
    (h : (u : Ql l) • v ∈ W₀) : v ∈ W₀ := by
  have := W₀.smul_mem ((u⁻¹ : (Ql l)ˣ) : Ql l) h
  rwa [smul_smul, Units.inv_mul, one_smul] at this

theorem core_lin {Xk : SmallScheme₂} {r : ℕ} {I : Type} (S : Finset I) (N : I → Submodule ℤ_[l] (IntegralAdicCohomology l Xk r))
    (L : Submodule ℤ_[l] (IntegralAdicCohomology l Xk r)) (hL : ∀ t, (∀ x ∈ S, t ∈ N x) → t ∈ L)
    (hd : ∀ x ∈ S, ∀ a b : IntegralAdicCohomology l Xk r, (∃ ν : ℤ_[l], ν • a + b ∈ N x) ∨ (∃ ν : ℤ_[l], ν • b + a ∈ N x))
    {H : Type} (actK : H → (Xk ⟶ Xk))
    (htr : ∀ x ∈ S, ∀ y ∈ S, ∃ h, ∀ t ∈ N x, adicPullback (l := l) (actK h) r t ∈ N y)
    (ψ : H → (Ql l)ˣ) (E : Submodule (Ql l) (V l Xk r))
    (hE : ∀ v ∈ E, ∀ h, pb l (actK h) r v = (ψ h : Ql l) • v) :
    Module.finrank (Ql l) E ≤ Module.finrank (Ql l) ↥(EllAdicSpan L ⊓ E) + 1 := by
  have hSL : S.inf N ≤ L := fun t ht => hL t fun x hx => (Finset.inf_le hx : S.inf N ≤ N x) ht
  by_cases hS : S.Nonempty
  swap
  · have hW : ∀ v : V l Xk r, v ∈ EllAdicSpan L := fun v => mem_WV_of_le hSL v (mem_WV_finset_inf S N v fun y hy => absurd ⟨y, hy⟩ hS)
    refine corank _ 0 (fun v => ⟨0, ?_⟩) E
    simpa using hW v
  by_cases hf : FiniteDimensional (Ql l) E
  swap
  · rw [Module.finrank_of_not_finite hf]; exact Nat.zero_le _
  obtain ⟨x₀, hx₀⟩ := hS
  obtain ⟨g, hg⟩ := quot_rank (Set.range (gv (l := l) (X := Xk) (r := r))) (span_range_gv Xk r) (EllAdicSpan (N x₀)) (by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    rcases hd x₀ hx₀ a b with ⟨ν, h⟩ | ⟨ν, h⟩
    · refine Or.inl ⟨-sc ν, ?_⟩
      have := gv_mem_ellAdicSpan h
      rw [gv_map_add, gv_map_smul] at this
      rwa [neg_smul, sub_neg_eq_add, add_comm]
    · refine Or.inr ⟨-sc ν, ?_⟩
      have := gv_mem_ellAdicSpan h
      rw [gv_map_add, gv_map_smul] at this
      rwa [neg_smul, sub_neg_eq_add, add_comm])
  have h1 := corank (EllAdicSpan (N x₀)) g hg E
  have hle : EllAdicSpan (N x₀) ⊓ E ≤ EllAdicSpan L ⊓ E := by
    rintro v ⟨hv, hvE⟩
    refine ⟨mem_WV_of_le hSL v (mem_WV_finset_inf S N v fun y hy => ?_), hvE⟩
    obtain ⟨h, hh⟩ := htr x₀ hx₀ y hy
    have := map_mem_WV_of_forall_gv (pb l (actK h) r) (N x₀) (N y) (fun t ht => by rw [pb_gv_eq_gv_adicPullback]; exact gv_mem_ellAdicSpan (hh t ht)) v hv
    rw [hE v hvE h] at this
    exact sc_inv_mem _ _ _ this
  have : FiniteDimensional (Ql l) ↥(EllAdicSpan L ⊓ E) := Submodule.finiteDimensional_inf_right _ _
  have h2 := Submodule.finrank_mono hle
  omega

end DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
open DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice
variable {l : ℕ} [Fact l.Prime]

theorem mem_classesPulledBackLevelwise_of_forall_point {X Xk : SmallScheme₂} (r : ℕ) (ι : Xk ⟶ X) (S : Finset X) (U : X.Opens) (hS : (U : Set X) = (S : Set X)ᶜ)
    (hcl : ∀ x ∈ S, IsClosed ({x} : Set X)) (ιU : Xk ⟶ U.toScheme) (e : ιU ≫ U.ι = ι)
    (hUb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull ιU (Zn l n) r)) (t : IntegralAdicCohomology l Xk r)
    (ht : ∀ x ∈ S, ∀ (V : X.Opens) (hUV : U ≤ V), (V : Set X) = ((S : Set X) \ {x})ᶜ →
      t ∈ ClassesPulledBackLevelwise (ιU ≫ X.homOfLE hUV) r) : t ∈ ClassesPulledBackLevelwise ι r := by
  intro n
  obtain ⟨a, ha⟩ := (hUb n).2 (t.1 n)
  obtain ⟨c, hc⟩ := mv_ind S U hS hcl n r a (fun x hx V hUV hV => by
    obtain ⟨b, hb⟩ := ht x hx V hUV hV n
    refine ⟨b, (hUb n).1 ?_⟩
    rw [← pc, hb, ha])
  exact ⟨c, by rw [← e, pc, hc, ha]⟩

theorem core3 {X Xk Xs : SmallScheme₂} (r : ℕ) (ι : Xk ⟶ X) (is : Xs ⟶ X) (S : Finset X) (U : X.Opens)
    (hS : (U : Set X) = (S : Set X)ᶜ) (ιU : Xk ⟶ U.toScheme) (hιU : ιU ≫ U.ι = ι)
    (hUb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull ιU (Zn l n) r))
    (hsb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull is (Zn l n) r))
    (hcy : ∀ (n : ℕ) (x : X), x ∈ S → ∀ (V : X.Opens) (hUV : U ≤ V), (V : Set X) = ((S : Set X) \ {x})ᶜ → 0 < n →
      ∃ c : EtaleHypercohomology (done (ZMod (l ^ n)) U.toScheme) (r : ℤ), ∀ a : EtaleHypercohomology (done (ZMod (l ^ n)) U.toScheme) (r : ℤ),
        ∃ (lam : ZMod (l ^ n)) (b : EtaleHypercohomology (done (ZMod (l ^ n)) V.toScheme) (r : ℤ)),
          a = lam • c + puL _ (X.homOfLE hUV) (r : ℤ) b)
    {H : Type} [CommGroup H] [Finite H] (act : H → (X ⟶ X)) (actK : H → (Xk ⟶ Xk))
    (hK : ∀ h, actK h ≫ ι = ι ≫ act h) (hm : ∀ h h', act (h * h') = act h' ≫ act h) (h1 : act 1 = 𝟙 X)
    (hinv : ∀ h, ∀ x ∈ S, (act h).base x ∈ S) (htr : ∀ x ∈ S, ∀ y ∈ S, ∃ h, (act h).base x = y)
    (α : X ⟶ X) (β : Xk ⟶ Xk) (his : is ≫ α = is) (hβ : β ≫ ι = ι ≫ α) :
    (∀ w ∈ EllAdicSpan (ClassesPulledBackLevelwise ι r), pb l β r w = w) ∧
    (∀ (γ : X ⟶ X) (γK : Xk ⟶ Xk), γK ≫ ι = ι ≫ γ → ∀ w ∈ EllAdicSpan (ClassesPulledBackLevelwise ι r), pb l γK r w ∈ EllAdicSpan (ClassesPulledBackLevelwise ι r)) ∧
    ∀ (ψ : H →* (Ql l)ˣ) (E : Submodule (Ql l) (V l Xk r)),
      (∀ v ∈ E, ∀ h, pb l (actK h) r v = (ψ h : Ql l) • v) →
      Module.finrank (Ql l) E ≤ Module.finrank (Ql l) ↥(EllAdicSpan (ClassesPulledBackLevelwise ι r) ⊓ E) + 1 := by
  classical
  have hcl : ∀ x ∈ S, IsClosed ({x} : Set X) :=
    pts_closed S (isOpen_compl_iff.1 (hS ▸ U.isOpen)) act hm h1 htr
  let Vx : X → X.Opens := fun x => ⟨_, open_compl S hcl {x}⟩
  have hUm : ∀ p, p ∈ U ↔ p ∉ S := fun p => by
    have := Set.ext_iff.1 hS p
    simpa using this
  have hVx : ∀ x p, p ∈ Vx x ↔ (p ∈ S → p = x) := fun x p => by
    change p ∈ ((S : Set X) \ {x})ᶜ ↔ _
    simp
  have uV : ∀ x, U ≤ Vx x := fun x p hp => (hVx x p).2 fun h => absurd h ((hUm p).1 hp)
  have hfix : ∀ t ∈ ClassesPulledBackLevelwise ι r, adicPullback (l := l) β r t = t := fun t ht => Subtype.ext (funext fun n => by
    obtain ⟨b, hb⟩ := ht n
    have hα : ConstantSheafCohomology.pull α (Zn l n) r b = b := (hsb n).1 (by rw [← pc, his])
    rw [IntegralAdicCohomology.pull_apply, ← hb, ← pc, hβ, pc, hα])
  refine ⟨fun w hw => ?_, fun γ γK e w hw => ?_, fun ψ E hE => ?_⟩
  · have := map_mem_WV_of_forall_gv (pb l β r - LinearMap.id) (ClassesPulledBackLevelwise ι r) ⊥ (fun t ht => by
      rw [LinearMap.sub_apply, pb_gv_eq_gv_adicPullback, hfix t ht, LinearMap.id_apply, sub_self]
      exact zero_mem _) w hw
    exact sub_eq_zero.1 (eq_zero_of_mem_WV_bot _ this)
  · exact map_mem_WV_of_forall_gv (pb l γK r) _ _ (fun t ht => by rw [pb_gv_eq_gv_adicPullback]; exact gv_mem_ellAdicSpan (adicPullback_mem_NS γK ι ι γ e r t ht)) w hw
  · refine core_lin S (fun x => ClassesPulledBackLevelwise (ιU ≫ X.homOfLE (uV x)) r) (ClassesPulledBackLevelwise ι r) (fun t ht => ?_) (fun x hx a b => ?_) actK
      (fun x hx y hy => ?_) (fun h => ψ h) E hE
    · refine mem_classesPulledBackLevelwise_of_forall_point r ι S U hS hcl ιU hιU hUb t fun x hx V hUV hV => ?_
      obtain rfl : V = Vx x := SetLike.coe_injective hV
      exact ht x hx
    · exact smul_add_mem_pulledBack_or (ιU ≫ X.homOfLE (uV x)) r (fun n => cyc_lev ιU (X.homOfLE (uV x)) n r (hUb n)
        (hcy n x hx (Vx x) (uV x) rfl)) a b
    · obtain ⟨h, hh⟩ := htr y hy x hx
      have hi : act h ≫ act h⁻¹ = 𝟙 X := by rw [← hm, inv_mul_cancel, h1]
      have hrange : Set.range ((Vx y).ι ≫ act h) ⊆ Set.range (Vx x).ι := by
        rintro _ ⟨p, rfl⟩
        rw [Scheme.Opens.range_ι, Scheme.Hom.comp_apply]
        refine (hVx x _).2 fun hq => ?_
        have hp : (act h⁻¹).base ((act h) ((Vx y).ι p)) = (Vx y).ι p := by
          have := Scheme.Hom.comp_apply (act h) (act h⁻¹) ((Vx y).ι p)
          rw [hi] at this
          exact this.symm
        have hpS : (Vx y).ι p ∈ S := hp ▸ hinv h⁻¹ _ hq
        have : (Vx y).ι p = y := (hVx y _).1 p.2 hpS
        rw [this]
        exact hh
      refine ⟨h, fun t ht => adicPullback_mem_NS (actK h) _ _ (IsOpenImmersion.lift (Vx x).ι ((Vx y).ι ≫ act h) hrange) ?_ r t ht⟩
      have e1 : (ιU ≫ X.homOfLE (uV y)) ≫ (Vx y).ι = ι := by rw [Category.assoc, Scheme.homOfLE_ι, hιU]
      have e2 : (ιU ≫ X.homOfLE (uV x)) ≫ (Vx x).ι = ι := by rw [Category.assoc, Scheme.homOfLE_ι, hιU]
      rw [← cancel_mono (Vx x).ι]
      calc (actK h ≫ ιU ≫ X.homOfLE (uV x)) ≫ (Vx x).ι = actK h ≫ (ιU ≫ X.homOfLE (uV x)) ≫ (Vx x).ι := by
            simp only [Category.assoc]
        _ = actK h ≫ ι := by rw [e2]
        _ = ι ≫ act h := hK h
        _ = ((ιU ≫ X.homOfLE (uV y)) ≫ (Vx y).ι) ≫ act h := by rw [e1]
        _ = _ := by simp only [Category.assoc, IsOpenImmersion.lift_fac]

theorem unip_lev {U Y : SmallScheme₂} (αU : U ⟶ U) (h : U ⟶ Y) (n r : ℕ)
    (hc : 0 < n → ∀ a : EtaleHypercohomology (done (ZMod (l ^ n)) U) (r : ℤ), ∃ b : EtaleHypercohomology (done (ZMod (l ^ n)) Y) (r : ℤ),
      puL _ αU (r : ℤ) a - a = puL _ h (r : ℤ) b) (a : TorsionEtaleCohomology l U n r) :
    ∃ b : TorsionEtaleCohomology l Y n r, ConstantSheafCohomology.pull αU (Zn l n) r a - a = ConstantSheafCohomology.pull h (Zn l n) r b := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have := TorsionEtaleCohomology.sub_zero (l := l) (X := U) r
    exact ⟨0, Subsingleton.elim _ _⟩
  obtain ⟨b, hb⟩ := hc hn (levelCohomologyEquiv U n r a)
  refine ⟨(levelCohomologyEquiv Y n r).symm b, (levelCohomologyEquiv U n r).injective ?_⟩
  rw [map_sub, levelCohomologyEquiv_pull, levelCohomologyEquiv_pull, AddEquiv.apply_symm_apply, hb]

theorem unip {X Xk : SmallScheme₂} (r : ℕ) (ι : Xk ⟶ X) (S : Finset X) (U : X.Opens) (hS : (U : Set X) = (S : Set X)ᶜ)
    (hcl : ∀ x ∈ S, IsClosed ({x} : Set X)) (ιU : Xk ⟶ U.toScheme) (hιU : ιU ≫ U.ι = ι)
    (hUb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull ιU (Zn l n) r)) (α : X ⟶ X) (β : Xk ⟶ Xk) (hβ : β ≫ ι = ι ≫ α)
    (αU : U.toScheme ⟶ U.toScheme) (hαU : αU ≫ U.ι = U.ι ≫ α)
    (hun : ∀ (n : ℕ) (x : X), x ∈ S → ∀ (V : X.Opens) (hUV : U ≤ V), (V : Set X) = ((S : Set X) \ {x})ᶜ →
      ∀ a : TorsionEtaleCohomology l U.toScheme n r, ∃ b : TorsionEtaleCohomology l V.toScheme n r,
        ConstantSheafCohomology.pull αU (Zn l n) r a - a = ConstantSheafCohomology.pull (X.homOfLE hUV) (Zn l n) r b) (v : V l Xk r) :
    pb l β r v - v ∈ EllAdicSpan (ClassesPulledBackLevelwise ι r) := by
  have hβU : β ≫ ιU = ιU ≫ αU := by
    rw [← cancel_mono U.ι, Category.assoc, Category.assoc, hαU, hιU, hβ, ← Category.assoc, hιU]
  have := map_mem_WV_of_forall_gv (pb l β r - LinearMap.id) (⊤ : Submodule ℤ_[l] (IntegralAdicCohomology l Xk r)) (ClassesPulledBackLevelwise ι r) (fun t _ => ?_) v (mem_WV_top _ _ v)
  · exact this
  rename_i t _
  rw [LinearMap.sub_apply, pb_gv_eq_gv_adicPullback, LinearMap.id_apply, ← picardLefschetz_towerMap_sub]
  refine gv_mem_ellAdicSpan (mem_classesPulledBackLevelwise_of_forall_point r ι S U hS hcl ιU hιU hUb _ fun x hx V hUV hV n => ?_)
  obtain ⟨a, ha⟩ := (hUb n).2 (t.1 n)
  obtain ⟨b, hb⟩ := hun n x hx V hUV hV a
  refine ⟨b, ?_⟩
  have e : (adicPullback (l := l) β r t - t).1 n = ConstantSheafCohomology.pull β (Zn l n) r (t.1 n) - t.1 n := by
    rw [← IntegralAdicCohomology.pull_apply]; rfl
  rw [e, pc, ← hb, map_sub, ha, ← pc ιU αU, ← hβU, pc, ha]

end DworkFamily.DworkPicardLefschetz.AbstractPicardLefschetz₂
end
end
section

open CategoryTheory Limits AlgebraicGeometry EtaleCohomologyTheory CharactersWithLocalConditions AutomorphyLiftingStatement
noncomputable section
namespace DworkFamily.DworkPicardLefschetz
open DworkFamily.DworkGeometryAllRanks.SymmetrisedCharLattice AbstractPicardLefschetz₂

theorem coef_zmod_prime_pow₃ (l : ℕ) [Fact l.Prime] (n : ℕ) (h : 0 < n) : Coef (ZMod (l ^ n)) l n :=
  ⟨Fact.out, h, ⟨RingEquiv.refl _⟩⟩

theorem abstractPicardLefschetzUnipotent_holds : AbstractPicardLefschetzUnipotent := by
  intro l _ O K _ _ _ _ hl X XK Xs _ f hf fK ι _ fs is sqs S U hS hsm hQS ιU hιU sqU r hcy H _ _ act actK _ hK hm h1
    hinv htr α β his hβ αU hαU hun
  have := hQS U le_rfl
  have : Smooth (U.ι ≫ f) := hsm
  have hUb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull ιU (Zn l n) r) := fun n =>
    DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.pull_bij ιU r (fun n => by
      have := coef_zmod_prime_pow₃ l (n + 1) (Nat.succ_pos n)
      exact smoothTraitGenericRestriction_holds _ l (n + 1) O K hl U.toScheme XK (U.ι ≫ f) fK ιU sqU r) n
  have hsb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull is (Zn l n) r) := fun n =>
    DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.pull_bij is r (fun n => by
      have := coef_zmod_prime_pow₃ l (n + 1) (Nat.succ_pos n)
      exact properTraitSpecialRestriction_holds _ l (n + 1) O K hl X Xs f hf fs is sqs r) n
  have hcl := pts_closed S (isOpen_compl_iff.1 (hS ▸ U.isOpen)) act hm h1 htr
  obtain ⟨a, b, c⟩ := core3 r ι is S U hS ιU hιU hUb hsb (fun n x hx V hUV hV hn => by
      have := coef_zmod_prime_pow₃ l n hn
      exact hcy n (ZMod (l ^ n)) x hx V hUV hV) act actK hK hm h1 hinv htr α β his hβ
  refine ⟨EllAdicSpan (ClassesPulledBackLevelwise ι r), a, b, c, unip r ι S U hS hcl ιU hιU hUb α β hβ αU hαU fun n x hx V hUV hV a' => ?_⟩
  exact unip_lev αU (X.homOfLE hUV) n r (fun hn => by
    have := coef_zmod_prime_pow₃ l n hn
    exact hun n (ZMod (l ^ n)) x hx V hUV hV) a'

theorem abstractPicardLefschetz_holds : AbstractPicardLefschetz := by
  intro l _ O K _ _ _ _ hl X XK Xs _ f hf fK ι _ fs is sqs S U hS hsm hQS ιU hιU sqU r hcy H _ _ act actK _ hK hm h1
    hinv htr α β his hβ
  have := hQS U le_rfl
  have : Smooth (U.ι ≫ f) := hsm
  have hUb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull ιU (Zn l n) r) := fun n =>
    DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.pull_bij ιU r (fun n => by
      have := coef_zmod_prime_pow₃ l (n + 1) (Nat.succ_pos n)
      exact smoothTraitGenericRestriction_holds _ l (n + 1) O K hl U.toScheme XK (U.ι ≫ f) fK ιU sqU r) n
  have hsb : ∀ n, Function.Bijective (ConstantSheafCohomology.pull is (Zn l n) r) := fun n =>
    DworkFamily.DworkGeometryAllRanks.DworkGenericFibre.pull_bij is r (fun n => by
      have := coef_zmod_prime_pow₃ l (n + 1) (Nat.succ_pos n)
      exact properTraitSpecialRestriction_holds _ l (n + 1) O K hl X Xs f hf fs is sqs r) n
  exact ⟨EllAdicSpan (ClassesPulledBackLevelwise ι r), core3 r ι is S U hS ιU hιU hUb hsb (fun n x hx V hUV hV hn => by
      have := coef_zmod_prime_pow₃ l n hn
      exact hcy n (ZMod (l ^ n)) x hx V hUV hV) act actK hK hm h1 hinv htr α β his hβ⟩

end DworkFamily.DworkPicardLefschetz

end
end
