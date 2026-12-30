import Gln.AutomorphicForms.GeneralLinear.NumberFields.Statements.Representations.Steps

open NumberField Filter RamanujanSelberg
open GeneralLinearForms.SatakeSystemBackground (Sys res)
open GeneralLinearForms.Twisted (liftingCondition)
open Automorphic.Curve (extend)
open scoped Classical GeneralLinearForms.Twisted.AsaiTensorInduction

noncomputable section
namespace GeneralLinearForms.MainStatements₂
namespace Transfers
variable {K : Type} [Field K] [NumberField K]

theorem of_eq (a : IsobaricSumProperties K) {P : Isobaric K} {γ : Sys K} (h : P.roots =ᶠ[cofinite] γ) : ofRoots γ = P :=
  a.foundations.unique _ _ ((Classical.epsilon_spec (p := fun P : Isobaric K => P.roots =ᶠ[cofinite] γ) ⟨P, h⟩).trans h.symm)

theorem ae (a : IsobaricSumProperties K) (P : Isobaric K) : ∀ᶠ v in cofinite, Satake P v (P.roots v) := (a.has P).1.2.mono fun v h => (a.sat P v _).1 h

theorem mem (L : Langlands) (ε : K →+* Qbar) (z) : z ∈ L.sub ε ↔ ∀ a, L.gal z (ε a) = ε a := Subgroup.mem_iInf

variable {S : Scene}

theorem tr (P : Isobaric K) : ∃ φ, S.M.Tr φ P.roots := (S.M.aut K _).1 ((S.sum K).has P).2.1

theorem tr_of {φ} {γ : Sys K} (h : S.M.Tr φ γ) : S.M.Tr φ (ofRoots γ).roots :=
  (((liftingCondition S.M).rules K).2.2.1.congr φ γ _ h).2 ((S.sum K).ex γ ((S.M.aut K γ).2 ⟨φ, h⟩)).symm

theorem ring (g : S.GroupProperties K) (ε : K →+* Qbar) (P Q : Isobaric K) :
    S.chi ε (P + Q) = S.chi ε P + S.chi ε Q ∧ S.chi ε (tensor P Q) = S.chi ε P * S.chi ε Q ∧ S.chi ε (dual P) = star (S.chi ε P) := by
  obtain ⟨x, hx⟩ := g.ex ε
  obtain ⟨φ, hφ⟩ := tr (S := S) P
  obtain ⟨ψ, hψ⟩ := tr (S := S) Q
  have R := ((liftingCondition S.M).rules K).2.2.1
  have e : (P + Q).roots = P.roots + Q.roots := funext fun v => Multiset.add_bind _ _ _
  refine ⟨funext fun z => ?_, funext fun z => ?_, funext fun z => ?_⟩
  · rw [Pi.add_apply, g.eq ε (P + Q) x (φ + ψ) z hx (e ▸ ((S.dict K).eq φ ψ _ _ hφ hψ).2), g.eq ε P x φ z hx hφ, g.eq ε Q x ψ z hx hψ]
    unfold extend; split_ifs <;> simp
  · rw [Pi.mul_apply, g.eq ε (tensor P Q) x (φ * ψ) z hx (tr_of (R.mul φ ψ _ _ hφ hψ)), g.eq ε P x φ z hx hφ, g.eq ε Q x ψ z hx hψ]
    unfold extend; split_ifs <;> simp
  · rw [Pi.star_apply, g.eq ε (dual P) x (star φ) z hx (tr_of (R.star φ _ hφ)), g.eq ε P x φ z hx hφ]
    unfold extend; split_ifs <;> simp

theorem onto (g : S.GroupProperties K) (ε : K →+* Qbar) : ∃ J : S.M.H K →ₜ* S.L.sub ε, Function.Surjective J ∧
    ∀ (P : Isobaric K) φ, S.M.Tr φ P.roots → ∀ u, S.chi ε P (J u).val = φ u := by
  obtain ⟨x, hx⟩ := g.ex ε
  have c : ∀ u : S.M.Z, x⁻¹ * (x * u * x⁻¹) * x = u := fun u => by group
  refine ⟨⟨MonoidHom.mk' (fun u => ⟨x * u.val * x⁻¹, (g.mem ε x _ hx).2 ((c _).symm ▸ u.2)⟩) fun u w => Subtype.ext ?_, Continuous.subtype_mk (by fun_prop) _⟩,
    fun z => ⟨⟨_, (g.mem ε x _ hx).1 z.2⟩, Subtype.ext ?_⟩, fun P φ h u => (g.eq ε P x φ (x * u.val * x⁻¹) hx h).trans ?_⟩
  · change x * (u.val * w.val) * x⁻¹ = x * u.val * x⁻¹ * (x * w.val * x⁻¹)
    group
  · change x * (x⁻¹ * z.val * x) * x⁻¹ = z.val
    group
  · rw [c]; exact dite_eq_left u.2

theorem lift (g : S.GroupProperties K) (ε : K →+* Qbar) (s m : ℕ) (π : Fin s → CuspidalRep K) (r : UnitaryRep (Compact π) m) (P) (ρ : ∀ i, UnitaryRep (S.L.sub ε) (π i).n)
    (h : IsLift π r P) (k : ∀ i, S.L.IsParameter ε {π i} (ρ i)) (z : S.L.sub ε) : S.chi ε P z = (r fun i => ρ i z).val.trace := by
  obtain ⟨J, on, hJ⟩ := onto g ε
  obtain ⟨u, rfl⟩ := on z
  have e : ∀ i, LanglandsGroupStatements.HasEig (S.M.Fr K) ((ρ i).comp J) (Isobaric.roots {π i}) := fun i =>
    have ⟨φ, hφ⟩ := tr (S := S) {π i}
    ((S.dict K).eig _ _ _).2 ⟨φ, hφ, funext fun u => (hJ _ φ hφ u).symm.trans (k i _)⟩
  let σ : S.M.H K →ₜ* Compact π := ⟨MonoidHom.mk' (fun u i => ρ i (J u)) fun u w => funext fun i => by simp, continuous_pi fun i => ((ρ i).comp J).continuous⟩
  obtain ⟨φ, hφ, t⟩ := ((S.dict K).eig _ (r.comp σ) P.roots).1 (by
    filter_upwards [eventually_all.2 e, eventually_all.2 fun i => ae (S.sum K) {π i}] with v a b u f
    exact (h v (σ u) fun i => ⟨(b i).1, (a i u f).symm⟩).2.symm)
  exact (hJ P φ hφ u).trans (congrFun t u)

variable {E : Type} [Field E] [NumberField E] [Algebra K E]

theorem restriction (g : S.GroupProperties K) (g' : S.GroupProperties E) (ε : E →+* Qbar) (P : Isobaric K) :
    ∀ z ∈ S.L.sub ε, S.chi ε (baseChange E P) z = S.chi (ε.comp (algebraMap K E)) P z := by
  obtain ⟨ρ, hρ⟩ := (g.bijection (ε.comp (algebraMap K E))).parameter P
  have le : S.L.sub ε ≤ S.L.sub (ε.comp (algebraMap K E)) := fun z h => (mem _ _ _).2 fun a => (mem _ _ _).1 h _
  obtain ⟨Q, hQ, -⟩ := (g'.bijection ε).automorphic _ (ρ.comp ⟨Subgroup.inclusion le, continuous_inclusion le⟩)
  have e : ∀ z ∈ S.L.sub ε, S.chi ε Q z = S.chi (ε.comp (algebraMap K E)) P z := fun z h => (hQ ⟨z, h⟩).trans (hρ ⟨z, le h⟩).symm
  obtain ⟨wa, b⟩ := (liftingCondition S.M).base K E _ ((S.sum K).has P).2.1
  suffices h : baseChange E P = Q from h ▸ e
  refine of_eq (S.sum E) (MainTheorems₃.ae_of_fam S.M (liftingCondition S.M) ((S.sum E).has Q).2.1 wa fun p t γ hγ => ?_)
  obtain ⟨y, hy⟩ := (((liftingCondition S.M).rules E).2.2.2 p).1.ex t
  obtain ⟨x, hx⟩ := g'.ex ε
  obtain ⟨w, rfl⟩ : ∃ w, y = w * x := ⟨y * x⁻¹, by group⟩
  obtain rfl : t = (S.M.e p).comp ((S.M.gal w : Qbar →+* Qbar).comp ε) := RingHom.ext fun a => by
    rw [← hy a, map_mul, AlgEquiv.mul_apply, hx]; rfl
  obtain ⟨z, hz⟩ : ∃ z, S.M.j p γ = w * z * w⁻¹ := ⟨w⁻¹ * S.M.j p γ * w, by group⟩
  have m : z ∈ S.L.sub ε := (mem _ _ _).2 fun a => (S.M.gal w).injective (by
    simpa [hz] using (mem _ _ _).1 ((g'.fin _ p γ).1.2 hγ) a)
  refine .trans ?_ (b p _ γ hγ).symm
  rw [← (g'.fin _ p γ).2, RingHom.comp_assoc, ← (g.fin _ p γ).2, hz]
  exact ((g'.bijection ε).move Q w z).trans ((e z m).trans ((g.bijection _).move P w z).symm)

theorem induction (g : S.GroupProperties K) (g' : S.GroupProperties E) (d : S.TwistedDatumParameter) (ε : K →+* Qbar) (P : Isobaric E) :
    S.chi ε (induce K P) = ∑ ε' : E →+* Qbar with ε'.comp (algebraMap K E) = ε, S.chi ε' P := by
  funext z
  rw [Finset.sum_apply]
  by_cases hz : z ∈ S.L.sub ε
  swap
  · refine ((g.bijection ε).off _ z hz).trans (Finset.sum_eq_zero fun ε' h => (g'.bijection ε').off _ z fun k => hz ?_).symm
    exact (Finset.mem_filter.1 h).2 ▸ (mem _ _ _).2 fun a => (mem _ _ _).1 k _
  obtain ⟨N, _, _, _, _, -, ex, cyc⟩ := Twisted.s_cyc K E
  obtain ⟨u, rfl, hu⟩ := ex _ ε
  have hf := ((S.sum E).has P).1
  obtain ⟨l, l1, l2, l3⟩ := d K N (Twisted.AsaiTensorInduction.dat K N hf) (fun _ => P) u fun _ => rfl
  obtain ⟨Q, s, t⟩ := l3 _ (MainTheorems₃.Ind.r (n := P.toIsobaricSumUnshifted.rank)) MainTheorems₃.Ind.cont
  have e : induce K P = Q := of_eq (S.sum K) ((MainTheorems₃.Ind.sat hf cyc (S.par.functoriality.1 K N _).1 s).mono fun v h => (((S.sum K).sat Q v _).1 h).2)
  rw [e, ← MainTheorems₃.Ind.sum_emb hu]
  refine (t ⟨z, hz⟩).symm.trans (MainTheorems₃.Ind.tr _ _ (fun x c => ?_) fun x c => (g'.bijection _).off _ z fun k => c ?_)
  · rw [Twisted.cycleEntryTrace, pow_one]
    exact l2 _ () x (by rwa [pow_one] at c)
  · exact AlgHom.ext fun a => u.injective ((l1 _ _).trans ((mem _ _ _).1 k a))
end Transfers

open Transfers in
theorem s_transfers : St_transfers := fun S g d a K _ _ =>
  ⟨ring (g K), lift (g K), fun E _ _ _ => restriction (g K) (g E), fun E _ _ _ => induction (g K) (g E) d,
    fun r ε P z σ h k => have ⟨_, _, u, t⟩ := a K r; u P (.inl h) ▸ t ε z σ k, fun N _ _ _ _ ε s E _ _ _ P n h => by
      obtain rfl : n = fun i => (P i).toIsobaricSumUnshifted.rank := funext fun i => (h i).symm.trans ((S.sum _).max (P i) _ _ ((S.sum _).has _).1 .rfl).2.1.symm
      obtain ⟨l, l1, l2, l3⟩ := d K N
        { ι := Fin s, E := E, X := fun i => E i →ₐ[K] N, em := fun _ x => x.toRingHom, embeddingEquivariant := fun _ _ _ _ => rfl
          f := fun i => (P i).toIsobaricSumUnshifted, δ := fun i => (P i).roots, has := fun i => ((S.sum _).has _).1 } P ε fun _ => rfl
      exact ⟨l, l1, l2, fun m r c => (l3 m r c).imp fun _ q => q.2⟩⟩

end GeneralLinearForms.MainStatements₂
