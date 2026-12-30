import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.CuspForms.LatticeGroupHomology.EigenvalueRank
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.BarResolutionKilling
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.Basic
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ExactSequences
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.AbsenceExactSequence
import Gln.ArtinConjecture.AllFieldsProofs.EveryField.Automorphy.Devissage.ParabolicSystem
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
open Ch Function CategoryTheory _root_.ArtinAllFields.Top.HomotopyCayleyHamilton _root_.ArtinAllFields.Cx
open _root_.ArtinAllFieldsProofs.EfAuto.CohomologyComparison (HStable KillsChainHomology AbsentSys Y Φstd)
variable {ι κ L Γ I A V : Type} [Group Γ] [AddCommGroup A] [AddCommGroup V]

theorem ops {R : Type} [CommRing R] [Module R A] {Φ : Sys R Γ I A} {h : ι → A → A} (v : Φ.Valid) (hm : HStable Φ h) : Ops fun j => Φ.map Φ id (h j) :=
  ⟨v.isDifferentialGraded₂, fun j => (hm j).isHom v v⟩

variable [Field L] [Module L A] [Module L V] {ρ : Representation L Γ V}

def hmap (φ : ρ.IntertwiningMap ρ) (k : ℕ) : Module.End L (groupHomology (.of ρ) k) := ((groupHomology.functor L Γ k).map (Rep.ofHom φ)).hom

variable (ρ) in
theorem exists_cycles (k : ℕ) : ∃ (Z : ModuleCat.{0} L) (i : Z →ₗ[L] (Fin k → Γ) →₀ V) (c : Z →ₗ[L] groupHomology (.of ρ) k), (∀ l z, dd ρ k l (i z) = 0) ∧
    (∀ x, dd ρ k (k - 1) x = 0 → ∃ z, i z = x) ∧ Surjective c ∧ (∀ z, c z = 0 ↔ ∃ y, dd ρ (k + 1) k y = i z) ∧
    ∀ (φ : ρ.IntertwiningMap ρ) z, ∃ w, i w = Finsupp.mapRange.linearMap φ.toLinearMap (i z) ∧ c w = hmap φ k (c z) := by
  let X := groupHomology.inhomogeneousChains (.of ρ)
  refine ⟨X.cycles k, (X.iCycles k).hom, (X.homologyπ k).hom, fun l z => congr($(X.iCycles_d k l) z), exists_cycle (X := X),
    (ModuleCat.epi_iff_surjective (X.homologyπ k)).1 inferInstance, fun z => ⟨exists_boundary z, fun ⟨y, e⟩ => ?_⟩, fun φ z => ?_⟩
  · obtain rfl : X.toCycles (k + 1) k y = z := (ModuleCat.mono_iff_injective (X.iCycles k)).1 inferInstance (Eq.trans congr($(X.toCycles_i (k + 1) k) y) e)
    exact congr($(X.toCycles_comp_homologyπ (k + 1) k) y)
  · let f : X ⟶ X := (groupHomology.chainsFunctor L Γ).map (Rep.ofHom φ)
    exact ⟨HomologicalComplex.cyclesMap f k z, Eq.trans congr($(HomologicalComplex.cyclesMap_i f k) z) (cm_eq (Rep.ofHom φ) k _),
      congr($((HomologicalComplex.homologyπ_naturality f k).symm) z)⟩

section
variable {Φ : Sys L Γ I A} {e : V →ₗ[L] A} {fr : I → Γ} {h : ι → A → A} (hc : Bar.IsConst Φ ρ e fr) {g : ι → Module.End L V} (hg : ∀ j b, e (g j b) = h j (e b))
  (hm : HStable Φ h)
include hc hg hm

theorem exists_isHomologyWithOperators (v : I) (a : κ → FreeAlgebra L ι) (s : κ → L) (φ : κ → ρ.IntertwiningMap ρ) (eq : ∀ j, FreeAlgebra.lift L g (a j) = s j • (φ j).toLinearMap) (k : ℕ) :
    ∃ (Z : ModuleCat.{0} L) (i : Z →ₗ[L] _) (c : _), IsHomologyWithOperators (fun j => ArtinAllFieldsProofs.EfAuto.CohomologyComparison.act Φ h (a j)) (fun j => s j • hmap (φ j) k) k i c := by
  obtain ⟨v, one⟩ : ∃ v, fr v = 1 := ⟨Φ.act (fr v)⁻¹ v, by simp [hc.fr_act]⟩
  obtain ⟨Z, i, c, cyc, all, su, ker, op⟩ := exists_cycles ρ k
  have dg := hc.valid.isDifferentialGraded₂
  refine ⟨Z, hc.ofBar v k ∘ₗ i, c, fun _ => hc.ofBar_mem _ _, fun z => ?_, fun x m z => ?_, su, fun z => (ker z).trans
    ⟨fun ⟨y, p⟩ => ⟨hc.ofBar v _ y, by rw [hc.d_ofBar, p]; rfl⟩, fun ⟨y, p⟩ => ?_⟩, fun j z => ?_⟩
  · cases k with
    | zero => exact (dg.neg _ (by simp)).le (dg.d_mem (hc.ofBar_mem v (i z)))
    | succ k => rw [LinearMap.comp_apply, hc.d_ofBar, cyc, map_zero]
  · obtain ⟨H, -, p⟩ := hc.exists_htpy v
    obtain ⟨w, q⟩ := all (Bar.toBar ρ Φ e fr k x) (by
      cases k with
      | zero => rw [dd_eq_zero_of_ne _ (by omega)]; rfl
      | succ k => exact (hc.toBar_d m).symm.trans (by rw [z, map_zero]))
    exact ⟨w, H x, by simpa [z, q] using p k x m⟩
  · obtain ⟨y, m, p⟩ := dg.exists_homog (hc.ofBar_mem v (i z)) ⟨y, p.symm⟩
    refine ⟨_, (hc.toBar_d (n := k) m).symm.trans ?_⟩
    rw [p]
    induction i z using Finsupp.induction_linear with
    | zero => simp
    | add a b x y => simp only [map_add, x, y]
    | single g b => simp only [hc.ofBar_single, hc.toBar_of, Bar.barClassOfList_ofFn, hc.fr_act, one, mul_one]; exact Bar.cls_partialProd g b
  · obtain ⟨w, p, q⟩ := op (φ j) z
    refine ⟨s j • w, .trans (congrArg (hc.ofBar v k) ?_) (ArtinAllFieldsProofs.EfAuto.BarKillsPNat hc g hg hm v k _ _).symm, by rw [map_smul, q]; rfl⟩
    rw [map_smul, p, eq]; ext; simp

theorem rk_const (v : I) {s t : ι → L} (ne : ∀ j, s j ≠ 0) (φ : ι → ρ.IntertwiningMap ρ) (eq : ∀ j, g j = s j • (φ j).toLinearMap) (k : ℕ) :
    (ops hc.valid hm).rk (fun j => s j * t j) k = Module.finrank L ↥(⨅ j, (hmap (φ j) k).maxGenEigenspace (t j)) := by
  obtain ⟨Z, i, c, H⟩ := exists_isHomologyWithOperators hc hg hm v (.ι L) s φ (by simpa using eq) k
  simp only [ArtinAllFieldsProofs.EfAuto.AbsenceShortExact.act_ι] at H
  refine (H.rk_eq _ _).trans (LinearEquiv.ofEq _ _ (iInf_congr fun j => Submodule.ext fun x => ?_)).finrank_eq
  simp only [Module.End.mem_maxGenEigenspace, mul_smul, ← smul_sub, smul_pow, LinearMap.smul_apply, smul_eq_zero_iff_right (pow_ne_zero _ (ne j))]

theorem absent {θ : FreeAlgebra L ι →ₐ[L] L} (gone : ∀ k, ∃ (a : _) (φ : ρ.IntertwiningMap ρ), θ a ≠ 0 ∧ FreeAlgebra.lift L g a = φ.toLinearMap ∧ hmap φ k = 0) :
    AbsentSys Φ h θ := by
  intro n
  by_cases z : ∀ x ∈ DifferentialGrading.X (M := Φ.Ch) n, x = 0
  · exact ⟨1, by simp, fun x m _ => ⟨0, by simp [z x m]⟩⟩
  lift n to ℕ using not_lt.1 fun l => z fun x m => (hc.valid.isDifferentialGraded₂.neg n l).le m
  obtain ⟨v⟩ : Nonempty I := not_isEmpty_iff.1 fun _ => z fun x _ =>
    Sys.Ch.ind (fun s _ _ => Sys.of_eq_zero (.inl (Subsingleton.elim _ _))) (by simp) x
  obtain ⟨a, φ, ne, eq, z⟩ := gone n
  obtain ⟨Z, i, c, H⟩ := exists_isHomologyWithOperators hc hg hm v (fun _ : Unit => a) 1 (fun _ => φ) (by simpa using eq) n
  refine ⟨a, ne, fun x m cy => ?_⟩
  obtain ⟨x, y, rfl⟩ := H.all x m cy
  obtain ⟨w, p, q⟩ := H.op () x
  obtain ⟨u, r⟩ := (H.ker w).1 (by simp [q, z])
  exact ⟨u + ArtinAllFieldsProofs.EfAuto.CohomologyComparison.act Φ h a y, by rw [map_add, ← p, r, map_add, ArtinAllFieldsProofs.EfAuto.BarKillsPComm hc.valid hm]⟩

end

theorem rk_inner {p N : ℕ} {K : Type} [Field K] [NumberField K] {X : Side p K} {𝒮 : Submodule L (GA K N → A)} {h : ι → _} (v : (X.sys 𝒮 ∅).Valid)
    (hm : HStable (X.sys 𝒮 ∅) h) (v' : (X.sys 𝒮 .univ).Valid) (hm' : HStable (X.sys 𝒮 .univ) h)
    (cm : ∀ a b, Commute ((X.sys 𝒮 .univ).map (X.sys 𝒮 .univ) id (h a)) (Sys.map _ _ id (h b))) {t : ι → L}
    (ab : ∀ σ : Finset ℕ, (∃ j ∈ σ, 0 < j ∧ j < N) → AbsentSys (Φstd X 𝒮 σ) h (FreeAlgebra.lift L t)) (k) : (ops v hm).rk t k = (ops v' hm').rk t k := by
  obtain ⟨last, hY⟩ := ArtinAllFieldsProofs.EfAuto.yBasic_holds p N K L A X 𝒮 ι h v hm
  replace ab (i) (σ : Finset ℕ) (ne : σ.Nonempty) (le : σ ⊆ .Ioo i N) : AbsentSys (Y X 𝒮 σ i) h (FreeAlgebra.lift L t) := by
    induction i generalizing σ with
    | zero =>
      exact fun n => (ab σ (ne.imp fun _ m => ⟨m, Finset.mem_Ioo.1 (le m)⟩) n).imp fun a => And.imp_right (ArtinAllFieldsProofs.EfAuto.yZeroRes_holds p N K L A X 𝒮 ι h v hm σ le n a)
    | succ i ih =>
      have := Finset.mem_Ioo.1 (le ne.choose_spec)
      have le' := le.trans (Finset.Ioo_subset_Ioo_left i.le_succ)
      obtain ⟨m₁, m₂, inj, su, ex⟩ := ArtinAllFieldsProofs.EfAuto.yExact_holds p N K L A X 𝒮 σ (i + 1) v (by omega) (by omega) le
      exact ArtinAllFieldsProofs.EfAuto.absentSES_holds L _ _ _ _ _ _ ι h _ (hY _ _).1 (hY _ _).1 (hY _ _).1 m₁ m₂ (hY _ _).2 (hY _ _).2 (hY _ _).2 inj su ex
        (ih _ (by simp) (Finset.insert_subset (by simp; omega) le')) (ih _ ne le')
  let P (Φ : Sys L (GeneralLinearOver K N) (SubspaceFlagVertex K N) (GA K N → A)) : Prop := (∀ a b, Commute (Φ.map Φ id (h a)) (Φ.map Φ id (h b))) ∧
    ∀ o : Ops fun j => Φ.map Φ id (h j), o.rk t k = (ops v' hm').rk t k
  suffices ∀ i ≤ N - 1, P (Y X 𝒮 ∅ i) from (last ▸ this _ le_rfl : P (X.sys 𝒮 ∅)).2 _
  intro i le
  induction i with
  | zero =>
    rw [show Y X 𝒮 ∅ 0 = X.sys 𝒮 .univ from congrArg₂ (Sys.mk _ _) (by simp) (by ext s f; simp [Side.alive, Side.Allows, funext_iff])]
    exact ⟨cm, fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨cm, eq⟩ := ih (by omega)
    have ex := ArtinAllFieldsProofs.EfAuto.yExact_holds p N K L A X 𝒮 ∅ (i + 1) v (by omega) (by omega) (by simp)
    rw [Nat.add_sub_cancel] at ex
    obtain ⟨m₁, m₂, inj, su, ex⟩ := ex
    have o (σ i) := ops (hY σ i).1 (hY σ i).2
    refine ((o ∅ i).rk_quot (o ∅ (i + 1)) cm (m₂.isHom (hY _ _).1 (hY _ _).1) su (ArtinAllFieldsProofs.EfAuto.AbsenceShortExact.map_act m₂ (hY _ _).2 (hY _ _).2) fun n => ?_).imp_right
      fun e _ => e.trans (eq _)
    obtain ⟨a, ne, ki⟩ := ab i (insert (i + 1) ∅) (by simp) (by simp; omega) n
    have f := m₁.isHom (hY _ _).1 (hY _ _).1
    refine ⟨a, ne, fun x m c z => ?_⟩
    obtain ⟨w, e⟩ := ex.ge z
    have pt := f.deg.map_part (o _ _).dg (o _ _).dg n w
    rw [e, add_zero, IsDifferentialGraded.part_self _ m] at pt
    obtain ⟨y, e⟩ := ki _ ((o _ _).dg.part_mem n w) (inj (by rw [← f.comm, pt, c, map_zero]))
    exact ⟨_, ex.le ⟨y, rfl⟩, by rw [f.comm, ← e, ArtinAllFieldsProofs.EfAuto.AbsenceShortExact.map_act m₁ (hY _ _).2 (hY _ _).2, pt]; rfl⟩

end ArtinAllFields.EF.Sh.PatchedCuspForms.LatticeGroupHomology
