import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.LeadingOperator
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Patching.SummandQuotientDefs
noncomputable section
set_option backward.isDefEq.respectTransparency false
open CategoryTheory
namespace ArtinAllFields.SphereSpectrum.Pat
open Ch
namespace Word
open Tate SmithTheory
variable {p : ℕ} [Fact p.Prime] [StableData p] [Stable p] [StableOps p] [StableUniv p] {I J K ι κ : Type} [SmallCategory I] [SmallCategory J]
  [SmallCategory K] {A B α : ι → Type} [∀ i, CommRing (A i)] [∀ i, Algebra (ZMod p) (A i)] [∀ i, CommGroup (B i)] [Field κ] [Algebra (ZMod p) κ]
  {β : ∀ i, B i →* A i} {ξ : (∀ i, A i) →+* κ} (pt : Patchable p β (Units.coeHom κ) ξ) (Y : ∀ i, Layer p (β i) J (α i)) (w : ∀ i, List (α i))

theorem isModule_complex_of_bounded (X : LinearComplexDiagram κ J) {b} (h : ∀ j, ∃ σ : Module.End κ (X.obj j), Bdd σ b) : IsMod (X.cx p (Units.coeHom κ)) := by
  refine ⟨fun j a b c e x _ => ⟨0, ?_⟩, b, fun n l j x m c => ?_⟩
  · simp only [X.action_complex_eq_smul p, Units.coeHom_apply, ← e, add_smul, sub_self, map_zero]
  · obtain ⟨_, t, -, -, e⟩ := h j.1
    exact ⟨t x, by simpa [c] using e n l x m⟩

structure Sheet extends Oper pt Y w where
  good : IsGood ξ Y w
  sp : Tate.Splitting ((pt.lift fun i => (Y i).X).res R) z

variable {Y w}

theorem nonempty_sheet (good : IsGood ξ Y w) : Nonempty (Sheet pt Y w) := by
  obtain ⟨O⟩ := nonempty_oper pt Y w good.interior
  obtain ⟨T, S, t, s, π, σ, a, b, c, e⟩ := StableOps.split O.R.free O.sph fun j => (O.conj j).fitting (good.fitting j.1)
  exact ⟨O, good, T, S, t, s, π, σ, a, b, c, e⟩

namespace Sheet
variable {pt} (S : Sheet pt Y w)

def incl (j) (x : S.sp.S.M j) : Patched ξ fun i => (Y i).X.obj j.1 := S.R.ε j (S.sp.σ j x)

theorem sph_incl : Sph (𝟭 _) S.sp.s (pt.lift fun i => (Y i).X) 0 S.incl := S.sp.sph_σ.post (StableData.Lift.sph_res _ S.R)

theorem sect (j) : Sect (patchedOperator₂ ξ Y w j.1) (S.incl j) := (S.conj j).sect (cm' S.sp.sph_σ.isMap j)
  ((tel_of_isTelescope S.sp.tel S.sph.isMap j).sect (cm' S.sph.isMap j) (fun k => cm' (S.sp.tel.isMap k) j) (cm' S.sp.sph_σ.isMap j) (toZ (S.sp.S.isDG j))
    (toZ (S.sp.T.isDG j)) (S.sp.qis j))

include S in
theorem isMod_kcx_patched : IsMod (unitsPatchedComplex ξ fun i => (Y i).X) := S.good.bdd.elim fun _ h => isModule_complex_of_bounded _ fun j => ⟨1, pat.bdd_one ξ (h · j)⟩

theorem isMod : IsMod S.sp.S := isMod_sub (u := 𝟭 J) S.isMod_kcx_patched S.sph_incl.isMap fun j => (S.sect j).inj 0

theorem chains [ChainData p] [ChainLaws p] {v : K ⥤ J} {j : ℕ} {E : Cx (p ^ j) (K × SingleObj κˣ)} (h : Shows ξ Y w v E) :
    ∃ N ρ f, IsRed E N ρ ∧ Integral (S.sp.s.comap (ix κˣ v)) E N ρ f ∧ ∀ c, IsQuasiIsomorphism (f c) := by
  have := ChainLaws.patch pt (fun i c => (Y i).X.proj (v.obj c)) ((pt.isPat fun i => (Y i).X).restrict v) h.integral h.red h.scalar h.ultra h.isMap h.square
  exact ⟨h.N, h.ρ, _, h.red, ChainLaws.pull this (S.sph_incl.comap (ix κˣ v)), fun c => (S.sect ((ix κˣ v).obj c)).qis (S.conj _).right
    (cm' S.sph_incl.isMap _) (cm' h.isMap c) (toZ (S.sp.S.isDG _)) (toZ (h.N.isDG c)) (h.localises c)⟩

set_option maxHeartbeats 800000 in
theorem tied [PerfectRing κ p] {Y₀ : ∀ i, Layer p (β i) K (α i)} (S₀ : Sheet pt Y₀ w) {u₀ : I ⥤ K} {u : I ⥤ J} {c : ∀ i : I, i ⟶ i} {b}
    (hc : ∀ i, End.of (c i) ^ p = 1) (triv : ∀ i, u₀.map (c i) = 𝟙 _) (h : ∀ i, LayerLinkData (Y₀ i) (Y i) u₀ u c b) : Tied c u₀ u S₀.sp.s S.sp.s := by
  have : CharP κ p := charP_of_injective_algebraMap' (ZMod p) p
  refine Tate.tied hc S.R S.sp S₀.sph_incl (pt.sph (fun i => (h i).V) (fun i => (Y₀ i).X) u₀ (fun i => (h i).down) fun i => (h i).sph_down)
    (pt.sph (fun i => (h i).V) (fun i => (Y i).X) u (fun i => (h i).up) fun i => (h i).sph_up) S.sph.isMap S₀.isMod_kcx_patched
    (isModule_complex_of_bounded _ fun j => ⟨_, pat.bdd ξ (fun i => ((h i).V.isHom _).deg) fun i => (h i).bdd_tube j⟩) S.isMod fun j => ?_
  let e := Tate.per κ c hc j
  have tr (X : Cx p (K × SingleObj κˣ)) (x) : (cc X (e.map (ix κˣ u₀))).g x = x :=
    (congrArg (X.map · x) (Prod.ext (triv j) rfl : (ix κˣ u₀).map e.c = 𝟙 _)).trans (X.map_id _ x)
  have br (X : Cx p (K × SingleObj κˣ)) := Br.triv _ (tr X) fun x : X.M _ => ZModModule.char_nsmul_eq_zero p x
  obtain ⟨a, ha⟩ := S₀.good.bdd
  choose V rV aug kV eq tV using fun i => (h i).core j
  choose r red tM using fun i => (h i).reduces j
  obtain ⟨v, uv, diag⟩ := S.diag (e.map (ix κˣ u)) rfl red (S₀.good.interior _)
  have bV := tate_br_patched_map ξ e rfl (fun i => (h i).V) kV
  have bM := tate_br_patched_map ξ (e.map (ix κˣ u)) rfl (fun i => (Y i).X) (r := r) fun i => let ⟨_, _, _, k, _⟩ := red i; k
  have q := pat.isEquiv ξ eq
  have t := pat.triangle ξ (fun i => (kV i).deg) tV
  exact ⟨br _, ⟨a, b, .of (cc (unitsPatchedComplex ξ fun i => (Y₀ i).X) (e.map (ix κˣ u₀))) (R := κ) (σ := 1) (funext (tr _)) (pat.bdd_one ξ (ha · _)),
      short_patched_of_bdd ξ e rfl (fun i => (h i).V) fun i => (h i).bdd_tube j, short_patched_of_bdd ξ (e.map (ix κˣ u)) rfl (fun i => (Y i).X) fun i => (h i).bdd j⟩,
    Patched ξ V, inferInstance, inferInstance, _, _, pat.map ξ 0 aug, _, ⟨bV, br _, .of q.1, fun x _ => (t x).symm⟩,
    ⟨bV, bM, .of q.1, fun x _ => (pat.triangle ξ (fun i => (h i).sph_up.isMap.deg (j, .star _)) tM x).trans (t x).symm⟩, q.qis,
    (S₀.sect (u₀.obj j, .star _)).smul (pat.isDifferentialGraded_patched _ _) uv, diag⟩

end Sheet
end Word

end ArtinAllFields.SphereSpectrum.Pat
