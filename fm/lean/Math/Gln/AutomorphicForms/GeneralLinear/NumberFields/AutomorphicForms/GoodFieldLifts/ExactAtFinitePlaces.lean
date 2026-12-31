import Gln.AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.GoodFieldLocal.Statement

open NumberField Filter Complex RamanujanSelberg Matrix MeasureTheory
open GaussianFoundations QuaternionForms QuaternionForms.Local.Fields
open GaussianFoundations.Motives (Qbar GalQ)
open Automorphic (IsChar ind)
open Automorphic.Curve (extend)
open scoped Classical

noncomputable section
namespace GeneralLinearForms.GoodFieldModel
open GeneralLinearForms.SatakeSystemBackground GeneralLinearForms.LanglandsGroupStatements GeneralLinearForms.Local GeneralLinearForms.Main.Top

theorem s_liftsRec (M : Model) (R : M.Rules) (n : M.EmbeddingsMatchPlaces) (w : M.Well) (gd : M.Good) (K : Type) [Field K] [NumberField K] (gK : GoodField K)
    (sph : Spherical K M.fam) : LiftsRec K M.fam := fun s f hf m r => by
  have nz : ∀ {d} (U : unitaryGroup (Fin d) ℂ), 0 ∉ U.val.charpoly.roots := fun U h => by simpa using s_uni _ U 0 h
  have y : ∀ i v a, Sat v (f i).φ a → (⟨1, fun _ => f i, 0⟩ : RealIsobaricSum K).HasIsobaricSatakeParameters v a := fun i v a h => ⟨fun _ => a, fun _ => h, by simp⟩
  have has : ∀ i, Has ⟨1, fun _ => f i, 0⟩ (FunctorialLifts₂.sat (f i)) := fun i => ⟨fun _ => rfl, (hf i).mono fun v h => y i v _ (FunctorialLifts₂.HasSatakeParameterAt.sat h)⟩
  choose ψ tψ using fun i => (M.aut K _).1 ⟨((R K).1.sat _ _ (has i)).1, .inl gK⟩
  choose ρ c e using fun i => Automorphic.isChar_iff.1 (show IsChar (f i).n (ψ i) by simpa [RealIsobaricSum.rank] using ((R K).2.2.1.dim _ _ _ (tψ i) (has i)).1)
  let P : M.H K →ₜ* UnitaryGroupProduct fun i => (f i).n := ⟨MonoidHom.pi ρ, continuous_pi c⟩
  let φ : C(M.H K, ℂ) := ⟨fun u => (r (P u)).val.trace, (continuous_subtype_val.comp (r.comp P).continuous).matrix_trace⟩
  obtain ⟨γ, tφ⟩ := M.sys K φ m (Automorphic.isChar_iff.2 ⟨(r.comp P).toMonoidHom, (r.comp P).continuous, fun _ => rfl⟩) (.inl gK)
  obtain ⟨Y, hY, h⟩ := sph γ ((M.aut K γ).2 ⟨φ, tφ⟩).1
  have key : ∀ (p : Nat.Primes) (t : K →+* PadicAlgCl p), ∃ l : CompletionLanglandsSubgroup t →ₜ* UnitaryGroupProduct fun i => (f i).n, ∀ g : CompletionLanglandsSubgroup t,
      (∀ i, M.fam t (FunctorialLifts₂.sat (f i)) g = (l g i).val.trace) ∧ M.fam t γ g = (r (l g)).val.trace := fun p t => by
    obtain ⟨J, hJ⟩ := ((R K).2.2.2 p).1.hom t
    exact ⟨P.comp J, fun g => ⟨fun i => by rw [w K _ _ (tψ i), hJ, ← e]; rfl, by rw [w K _ _ tφ, hJ]; rfl⟩⟩
  refine ⟨Y, γ, hY, fun v U hU => ?_, key⟩
  obtain ⟨p, t, pl⟩ := (n K).1 v
  obtain ⟨l, hl⟩ := key p t
  refine (h p t v pl _).2 fun g hg j d => ?_
  have : (r (l ⟨g, hg⟩)).val.charpoly.roots = (r (U ^ j)).val.charpoly.roots := lift_roots r fun i =>
    vandermonde_moment_uniqueness.2 _ _ (fun h => (Multiset.mem_add.1 h).elim (nz _) (nz _)) fun k _ => by
      have := gd K _ _ (has i) (.inl gK) p t v _ pl (y i v _ (hU i)) _ (pow_mem hg k) (j * k) (by rw [Prod.pow_fst, deg_pow, d]; push_cast; ring)
      rw [uni_pow, uni_pow, ← Pi.pow_apply, ← map_pow, ← (hl _).1, Pi.pow_apply, ← pow_mul, ← uni_pow]
      exact this
  refine (hl ⟨g, hg⟩).2.trans ?_
  rw [FunctorialLifts₂.ps, uni_pow, ← map_pow, trace_eq_sum_roots_charpoly, trace_eq_sum_roots_charpoly, this]

end GeneralLinearForms.GoodFieldModel
