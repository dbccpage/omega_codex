import Gln.ArtinConjecture.AllFields.RigidSpaces.OperatorQuotient
import Gln.ArtinConjecture.AllFields.RigidSpaces.ChangeOfCoefficients
namespace ArtinAllFieldsProofs.ConjugatedBruhatMaps
open CategoryTheory IsLocalRing ArtinAllFields.OperatorCalculus

variable {A R : Type} [CommRing A] [CommRing R] {Y Y₁ : Cx A} {x : A →+* R} {j : ℤ}

theorem val_back {z f : End Y} {z₁ f₁ : End Y₁} {a : Y ⟶ Y₁} {b : Y₁ ⟶ Y} {c : A} {r : R} (ab : ArtinAllFields.OperatorCalculus.Null x (a ≫ b - c • 𝟙 Y))
    (zb : ArtinAllFields.OperatorCalculus.Null x (z₁ ≫ b - b ≫ z)) (fb : ArtinAllFields.OperatorCalculus.Null x (f₁ ≫ b - b ≫ f)) (h : Val x z₁ j f₁ r) :
    Val x z j (c • f) (x c * r) := by
  rw [RankOneValues.val_iff] at h ⊢
  rw [RankOneValues.rho_smul]
  obtain ⟨n, h⟩ := h
  refine ⟨n, LinearMap.ext fun v => ?_⟩
  have e (v) : RankOneValues.hmap (tens x) j b (RankOneValues.hmap (tens x) j a v) = x c • v := by
    have := RankOneValues.cohomologyMap_congr_of_rankAt (tens x) (ab j)
    rw [RankOneValues.cohomologyMap_comp₆] at this
    refine (LinearMap.congr_fun this v).trans ?_
    change RankOneValues.rho (tens x) j (c • (1 : End Y)) v = _
    rw [RankOneValues.rho_smul, map_one, LinearMap.smul_apply, Module.End.one_apply]
  have p (n : ℕ) (v) : RankOneValues.hmap (tens x) j b ((RankOneValues.rho (tens x) j z₁ ^ n) v) = (RankOneValues.rho (tens x) j z ^ n) (RankOneValues.hmap (tens x) j b v) := by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, RankOneValues.rho_square _ zb, ih]
  have h := congr(RankOneValues.hmap (tens x) j b ($h (RankOneValues.hmap (tens x) j a v)))
  simp only [Module.End.mul_apply, LinearMap.smul_apply, map_smul, p, RankOneValues.rho_square _ fb, e] at h ⊢
  rw [h, smul_smul, mul_comm]

variable [IsLocalRing R] [IsNoetherianRing R]

theorem mem_of_forall_mk {I : Ideal R} {r : R}
    (h : ∀ t : ℕ, Ideal.Quotient.mk (maximalIdeal R ^ t) r ∈ I.map (Ideal.Quotient.mk (maximalIdeal R ^ t))) : r ∈ I := by
  by_cases ne : I = ⊤
  · simp [ne]
  have : Nontrivial (R ⧸ I) := Ideal.Quotient.nontrivial_iff.2 ne
  have : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
  have : IsLocalHom (Ideal.Quotient.mk I) := .of_surjective _ Ideal.Quotient.mk_surjective
  rw [← Ideal.Quotient.eq_zero_iff_mem, ← Ideal.mem_bot, ← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal (R ⧸ I)) (IsLocalRing.maximalIdeal.isMaximal _).ne_top]
  refine Ideal.mem_iInf.2 fun t => ?_
  have k := h t
  rw [← Ideal.mem_comap, Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker] at k
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 k
  rw [map_add, Ideal.Quotient.eq_zero_iff_mem.2 ha, zero_add]
  refine Ideal.pow_right_mono ?_ t (Ideal.map_pow (Ideal.Quotient.mk I) _ t ▸ Ideal.mem_map_of_mem _ hb)
  exact Ideal.map_le_iff_le_comap.2 fun a ha => map_nonunit (Ideal.Quotient.mk I) a ha

theorem swap_op {φ : A →+* A} {s : R →+* R} (invol : ∀ r, s (s r) = r) (hs : s.comp x = x.comp φ) (L : Lift φ Y Y₁) {z : End Y}
    {𝔞 : Ideal R} {val} (df : Defines x (maximalIdeal R) z j 𝔞 val) {a : Y ⟶ Y₁} {b : Y₁ ⟶ Y} {c : A}
    (ab : ArtinAllFields.OperatorCalculus.Null x (a ≫ b - c • 𝟙 Y)) (zb : ArtinAllFields.OperatorCalculus.Null x (L.map z ≫ b - b ≫ z)) :
    (∀ r ∈ 𝔞, x c * s r ∈ 𝔞) ∧ ∀ f : End Y, ArtinAllFields.OperatorCalculus.Null x (L.map f ≫ b - b ≫ f) → x c * (s (val f) - val f) ∈ 𝔞 := by
  have keep (r : R) (hr : r ∈ maximalIdeal R) : s r ∈ maximalIdeal R := fun u => hr (invol r ▸ u.map s)
  have main (t : ℕ) : let g := Ideal.Quotient.mk (maximalIdeal R ^ t)
      (∀ r ∈ 𝔞, g (x c * s r) ∈ 𝔞.map g) ∧ ∀ f : End Y, ArtinAllFields.OperatorCalculus.Null x (L.map f ≫ b - b ≫ f) → g (x c * (s (val f) - val f)) ∈ 𝔞.map g := by
    intro g
    have nil : IsNilpotent ((maximalIdeal R).map g) :=
      ⟨t, by rw [← Ideal.map_pow, Ideal.map_quotient_self]; rfl⟩
    have nil' : IsNilpotent ((maximalIdeal R).map (g.comp s)) := by
      obtain ⟨t, e⟩ := nil
      exact ⟨t, le_bot_iff.1 ((Ideal.pow_right_mono (by
        rw [← Ideal.map_map]; exact Ideal.map_mono (Ideal.map_le_iff_le_comap.2 keep)) t).trans e.le)⟩
    obtain ⟨-, ea, vf⟩ := df _ g nil
    obtain ⟨cu, ea', vf'⟩ := df _ (g.comp s) nil'
    have es : (g.comp s).comp x = (g.comp x).comp φ := by rw [RingHom.comp_assoc, hs, ← RingHom.comp_assoc]
    simp only [es] at cu ea' vf'
    have low {Z : Cx A} {Z' : Cx A} {f : Z ⟶ Z'} (h : ArtinAllFields.OperatorCalculus.Null x f) : ArtinAllFields.OperatorCalculus.Null (g.comp x) f :=
      fun i => (h i).of_ker (fun a e => by simp [e]) fun a u => u.map g
    have zero : ArtinAllFields.OperatorCalculus.Null (g.comp x) ((0 : End Y₁) ≫ b - b ≫ (0 : End Y)) :=
      Htpy.null _ ⟨.ofEq (Limits.zero_comp.trans Limits.comp_zero.symm)⟩
    refine ⟨fun r hr => ?_, fun f hf => ?_⟩
    · have h : Val (g.comp x) (L.map z) j 0 (g (s r)) := by
        rw [← mem_ideal, Cuts.ideal_lift L cu, ea']
        exact Ideal.mem_map_of_mem (g.comp s) hr
      have k := val_back (low ab) (low zb) zero h
      rw [smul_zero, ← mem_ideal, ea] at k
      rw [map_mul]; exact k
    · have h : Val (g.comp x) (L.map z) j (L.map f) (g (s (val f))) := (Cuts.val_lift L cu).2 (vf' f)
      have k := val_back (low ab) (low zb) (low hf) h
      have := (Val.iff k).1 ((vf f).smul c)
      rw [ea] at this
      rw [map_mul, map_sub, mul_sub]; exact this
  exact ⟨fun r hr => mem_of_forall_mk fun t => (main t).1 r hr, fun f hf => mem_of_forall_mk fun t => (main t).2 f hf⟩

end ArtinAllFieldsProofs.ConjugatedBruhatMaps
