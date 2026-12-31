import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient
import Gln.ArtinConjecture.AllFields.RigidSpaces.Riesz.ValuesOfPowers
namespace ArtinAllFields.CyclicPatchedModules.MeasureSequences.InitialPointOperator
open CategoryTheory ArtinAllFields.OperatorCalculus
variable {A R : Type} [CommRing A] [CommRing R] {Y : OperatorCalculus.Cx A} {j : ℤ} {x : A →+* R} {z w f : End Y}

theorem vanishesMod_comp_comp_sub_smul {w : Y ⟶ Y} {I : Ideal A} {a : Y.X j ⟶ Y.X (j - 1)} {b : Y.X (j + 1) ⟶ Y.X j} {T}
    (h : w.f j - a ≫ Y.d _ _ - Y.d _ _ ≫ b - T ∈ I • (⊤ : Submodule A (Y.X j ⟶ Y.X j))) (g : Y ⟶ Y) {c : A} (e : T ≫ g.f j ≫ T = c • T) :
    RieszCalculus.HasRankModIdealHomotopy I 0 (w ≫ g ≫ w - c • w) j := by
  refine (RieszCalculus.hasRankModIdealHomotopy_iff rfl rfl).2 ⟨w.f j ≫ g.f j ≫ a + a ≫ g.f _ ≫ (w.f _ - Y.d _ _ ≫ a) - c • a, w.f _ ≫ g.f _ ≫ b + b ≫ g.f j ≫ T - c • b, .of_mem ?_⟩
  convert Submodule.mem_comap.1 (Submodule.smul_top_le_comap_smul_top I
    (Linear.leftComp A (Y.X j) (w.f j ≫ g.f j - a ≫ g.f _ ≫ Y.d _ j) + Linear.rightComp A (Y.X j) (g.f j ≫ T - c • 𝟙 _)) h) using 1
  simp only [LinearMap.add_apply, Linear.leftComp_apply, Linear.rightComp_apply]
  simp [e]; module

theorem val_of_sandwich {l u : R} {c : A} (h : Cuts x z j) (v : Val x z j z l) (e : u * l = 1) (k : RankAt x (z * f * z - c • z : End Y) j 0) :
    Val x z j f (u * x c) := by
  obtain ⟨r, hr⟩ := h.exists_val f
  have a := (v.mul hr (.inl (Htpy.null x ⟨.refl _⟩))).mul v (.inr (Htpy.null x ⟨.refl _⟩))
  rw [RankOneValues.val_iff, RankOneValues.rho_congr _ k, ← RankOneValues.val_iff] at a
  rw [hr.iff]
  convert Ideal.mul_mem_left _ (u * u) (a.iff.1 (v.smul c)) using 1
  linear_combination (u * x c - r * (1 + u * l)) * e

theorem unit_val (h : Cuts x z j) (e : ideal x z j = ⊥) : ∃ l, IsUnit l ∧ Val x z j z l :=
  (h.exists_val z).imp fun _ v => ⟨(h.isUnit v).map (Ideal.Quotient.lift _ (.id R) fun _ m => e.le m), v⟩

theorem exists_coeff_seq [IsNoetherianRing A] {y : (ℕ → A) →+* R} (h : Cuts (y.comp (Pi.constRingHom ℕ A)) z j) (e : ideal (y.comp (Pi.constRingHom ℕ A)) z j = ⊥) :
    ∃ (u : R) (φ : End Y →ₗ[A] A), IsUnit u ∧ (∀ f, Val (y.comp (Pi.constRingHom ℕ A)) z j f (u * y fun _ => φ f)) ∧
      ∀ f, Val y (seq fun _ => z) j (seq f) (u * y fun m => φ (f m)) := by
  set x := y.comp (Pi.constRingHom ℕ A)
  obtain ⟨n, k⟩ := h.one
  obtain ⟨c, uc, a, b, s, t, k⟩ := RankOneValues.rank_dvd k (pow_dvd_pow z n.le_succ)
  let w : End Y := c • z ^ (n + 1)
  have cw : Cuts x w j := h.pow_smul n.succ_ne_zero uc
  obtain ⟨_, ⟨l, rfl⟩, v⟩ := unit_val cw (Eq.trans (Ideal.ext fun _ => by simp only [mem_ideal]; exact val_pow_smul n.succ_ne_zero uc) e)
  let φ : End Y →ₗ[A] A := .proj 0 ∘ₗ s.hom ∘ₗ (⟨⟨fun f => (f.f j).hom (t.hom 1), fun _ _ => rfl⟩, fun _ _ => rfl⟩ : End Y →ₗ[A] Y.X j)
  have md (f : End Y) : RieszCalculus.HasRankModIdealHomotopy (RingHom.ker x) 0 (w * f * w - φ f • w : End Y) j := vanishesMod_comp_comp_sub_smul (w := w) k f (by
    have this (v) : t.hom v = v 0 • t.hom 1 := by rw [← map_smul]; exact congrArg _ (funext (Fin.forall_fin_one.2 (mul_one (v 0)).symm))
    ext v
    show t.hom (s.hom ((f.f j).hom (t.hom (s.hom v)))) = φ f • t.hom (s.hom v)
    rw [this (s.hom v), map_smul, map_smul, map_smul, this, smul_comm]; rfl)
  refine ⟨l⁻¹.1, φ, Units.isUnit _, fun f => (val_pow_smul n.succ_ne_zero uc).1 (val_of_sandwich cw v l.inv_mul (md f).rankAt), fun f => ?_⟩
  obtain ⟨L, hL⟩ := Lift.exists_const ℕ Y
  have cL := L.cuts (x := y) cw
  have vL := (Cuts.val_lift L (x := y) cw).2 v
  rw [hL] at cL vL
  rw [← val_pow_smul (x := y) n.succ_ne_zero (c := fun _ => c) uc, ← map_pow]
  obtain ⟨r, g, hg⟩ := Submodule.fg_iff_exists_fin_generating_family.1 (IsNoetherian.noetherian (RingHom.ker x))
  exact val_of_sandwich cL vL l.inv_mul ((RieszCalculus.HasRankModIdealHomotopy.pi (fun k (_ : ℕ) => g k) fun m => (md (f m)).le hg.ge).le
    (show _ ≤ RingHom.ker y from Ideal.span_le.2 (Set.range_subset_iff.2 fun k => hg.le (Submodule.subset_span ⟨k, rfl⟩)))).rankAt

theorem exists_read {m c} (h : Cuts x w j) (s : SplitAt x z j m) (hc : Val x w j (z ^ m) c) (u : IsUnit c) (e : ideal x w j = ⊥) :
    ∃ n : ℕ, ∀ d, Val x z j (w ^ n * w ^ n) d → IsUnit d ∧ ∀ f r, Val x w j f r → Val x z j (w ^ n * f * w ^ n) (r * d) := by
  obtain ⟨n, t⟩ := h.riesz j
  replace t := RankOneValues.rho_split_of_splitAt (tens x) t
  refine ⟨n, fun d hd => ⟨?_, fun f r v => ?_⟩⟩
  · obtain ⟨l, ul, hl⟩ := unit_val h e
    obtain ⟨b, hb⟩ := h.exists_val (z ^ m * z ^ m)
    simp only [RankOneValues.val_iff, map_mul, map_pow] at hc hd hl hb
    have := RankOneValues.V.through (n := n + n) (fun k => by
      obtain ⟨v, a, b⟩ := t k
      refine ⟨v * RankOneValues.rho (tens x) j w ^ n, ?_, by rw [← mul_assoc, b, pow_add]⟩
      rw [mul_assoc, pow_mul_comm, ← mul_assoc, a, pow_add]) hc hl hc
    rw [pow_add, hd.pow_mul_mul_pow_eq_smul (RankOneValues.rho_split_of_splitAt _ s)] at this
    have k : c * l ^ (n + n) * c - d * b ∈ ideal x w j := by rw [mem_ideal, RankOneValues.val_iff, map_zero]; exact this.sub (hb.smul d)
    exact isUnit_of_dvd_unit ⟨b, sub_eq_zero.1 (e.le k)⟩ ((u.mul (ul.pow _)).mul u)
  · simp only [RankOneValues.val_iff, map_mul, map_pow] at hd v ⊢
    rw [v.pow_mul_mul_pow_eq_smul t]; exact hd.smul r

end ArtinAllFields.CyclicPatchedModules.MeasureSequences.InitialPointOperator
