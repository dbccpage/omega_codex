import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.Defs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.IntegralDefs
import Gln.ArtinConjecture.AllFields.PatchedComplexes.Stages.Characters
import Gln.ArtinConjecture.AllFields.SphereSpectrum.PatchedLimit.FlatLemmas
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.SphereSpectrum.Lim
open CategoryTheory ArtinSoluble Iwasawa IsLocalRing Ch
open ArtinAllFields.SphereSpectrum.Pat (DGModule LinearComplexDiagram Patched mono)
open ArtinAllFields.Pat (StageIndex₂ StageUltrafilter₃ OO Qt StageRing pw ultraLimitHom)
variable {p j : ℕ} [Fact p.Prime] {R A A' B Γ J : Type} [CommRing R] [CommRing A] [CommRing A'] [CommGroup B] [CommGroup Γ] [TopologicalSpace Γ]
  [SmallCategory J]

theorem exists_tens (G : Grid Γ J) (φ : R →+* Iwasawa A Γ) (Y : OperatorCalculus.Cx R) (h : ∀ n > 0, Subsingleton (Y.X n)) :
    ∃ X, Nonempty (Tens G φ Y X) :=
  let ⟨X, b, is, nat⟩ := exists_bimodule_tensor_diagram (fun c => (G.act A c).comp φ) (fun u => .funLeft A A (G.map u)) (fun _ _ => by ext; simp [G.map_id])
    (fun _ _ _ => by ext; simp [G.map_comp]) (fun u _ => FlatTensorProducts.act_nat G u _) Y h
  ⟨X, ⟨b, is, nat⟩⟩

theorem FlatTensorProducts.exists_kill [IsFiniteZpModule p Γ] {O : Type} [CommRing O] [IsCoef p O] (G : Grid Γ J) (c) {x : Pt O Γ A} (nil : (p : A) ^ j = 0) {l : ℕ}
    (sm : ∀ t, x (of _ t) ^ p ^ l = 1) : ∃ e : ℕ, maximalIdeal _ ^ e ≤ RingHom.ker ((G.act A c).comp x.taylor) := by
  refine Ideal.exists_pow_le_of_le_radical_of_fg ?_ (IsNoetherian.noetherian _)
  rw [Ideal.radical_eq_sInf]
  refine le_sInf fun P ⟨le, pr⟩ μ hμ => ?_
  have hp : (p : Iwasawa O Γ) ∈ P := pr.mem_of_pow_mem j (le (by
    rw [RingHom.mem_ker, map_pow, map_natCast, ← map_natCast (algebraMap A _), ← map_pow, nil, map_zero]))
  have k : RingHom.ker (aug O Γ) ≤ P := ker_aug.le.trans (augIdeal_le.2 fun t _ => by
    obtain ⟨m, hm⟩ := IsFiniteZpModule.pow_mem (p := p) (⟨(G.q c).ker, G.isOpen c⟩ : OpenSubgroup Γ) t
    replace hm : G.q c (t ^ p ^ m) = 1 := hm
    have e : of O (t ^ p ^ (l + m)) - 1 ∈ P := le ((RingHom.sub_mem_ker_iff _).2 (by
      rw [RingHom.comp_apply, Pt.taylor_of, Pt.coe_chr, show x (of O (t ^ p ^ (l + m))) = 1 by simp [pow_add, pow_mul, sm], map_one, map_one, one_mul]
      refine LinearMap.ext fun f => funext fun y => ?_
      rw [G.act_of, pow_add, pow_mul', map_pow, hm]; simp))
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq (Fact.out : p.Prime) (of O t - 1) 1 (l + m)
    rw [sub_add_cancel, one_pow] at hr
    rw [map_pow, hr, add_right_comm, add_sub_cancel_right, mul_assoc, mul_assoc] at e
    exact pr.mem_of_pow_mem _ ((P.add_mem_iff_left (P.mul_mem_right _ hp)).1 e))
  have : aug O Γ μ ∈ maximalIdeal O := (isUnit_iff μ).not.1 hμ
  rw [IsCoef.maximalIdeal_eq, Ideal.mem_span_singleton] at this
  exact (Submodule.sub_mem_iff_left P (P.mem_of_dvd (map_dvd (algebraMap O _) this) (by simpa using hp))).1 (k (by simp))

variable [Algebra (ZMod p) A] [Algebra (ZMod (p ^ j)) A'] {π : A' →+* A} {β' : B →* A'} {β : B →* A} (th : IsThick p j π β' β)
  {C : LinearComplexDiagram A' J} {X : LinearComplexDiagram A J} (r : ∀ c, C.obj c →+ X.obj c)
include th

theorem isRed_of_flat {G : Grid Γ J} {φ : R →+* Iwasawa A' Γ} {Y : OperatorCalculus.Cx R} (fl : ∀ n, Module.Flat R (Y.X n)) (s : Tens G φ Y C)
    (t : Tens G ((mapCoeff Γ π).comp φ) Y X) (e : ∀ c n y f, r c (s.b c n y f) = t.b c n y (π ∘ f)) :
    Pat.IsRed (C.cx (p ^ j) β') (X.cx p β) fun c => r c.1 := FlatTensorProducts.isRed th r rfl s t e fun _ => ⟨⊥, by simp, fun _ => inferInstance⟩

theorem isRed_real {E : ImagQuad p} {F : Fld E} {S : F.Lev} {N : ℕ} {W : Type} [CommRing W] [Algebra ℤ_[p] W] [IsCoef p W]
    {G : Grid (S.Tor (N + 1)) J} {x : Pt (OO W) (S.Tor (N + 1)) A'} (sm : ∃ l : ℕ, ∀ t, x (of _ t) ^ p ^ l = 1)
    (s : Tens G x.taylor (ArtinAllFields.Pat.pat (ArtinAllFields.Pat.lim W _) (ArtinAllFields.Pat.stY W (.id (S.Tor (N + 1))) .univ)) C)
    (t : Tens G (x.map π).taylor (ArtinAllFields.Pat.pat (ArtinAllFields.Pat.lim W _) (ArtinAllFields.Pat.stY W (.id (S.Tor (N + 1))) .univ)) X)
    (e : ∀ c n y f, r c (s.b c n y f) = t.b c n y (π ∘ f)) : Pat.IsRed (C.cx (p ^ j) β') (X.cx p β) fun c => r c.1 := by
  refine FlatTensorProducts.isRed th r (x.taylor_map π) s t e fun c => ?_
  obtain ⟨k, le⟩ := FlatTensorProducts.exists_kill (j := j) G c (by rw [← Nat.cast_pow, ← map_natCast (algebraMap (ZMod (p ^ j)) A'), ZMod.natCast_self, map_zero]) sm.choose_spec
  refine ⟨_, le, fun n => FlatTensorProducts.flat_patched_mod_maximalIdeal_pow (ArtinAllFields.Pat.isLim W _) _ n (fun i => ?_) k⟩
  have h := ArtinAllFields.Pat.isSupp_supp i.2 (.univ : Set (S.Fam (N + 1)))
  refine FlatTensorProducts.projective_piece (ArtinAllFields.Pat.isDG_ordinaryChains ..) ((F.side i.2).valid_sys.projective fun s _ => ?_) (-n)
  have := ((F.side i.2).free_stalk (ArtinAllFields.Pat.isChar W (.id (S.Tor (N + 1))) i) h h s).1
  infer_instance

end ArtinAllFields.SphereSpectrum.Lim
