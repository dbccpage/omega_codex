import Gln.AnabelianGeometry.Foundations.GaloisRepresentations.FunctionFieldBaseChange.CommonElement
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear
open HE FunctionFieldLanglands CommonElement FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
theorem functionFieldGaloisRep_of_purity : LC → K0 → Z1 → Z2 → ExistsPowerRepresentations → FT := by
  intro lc k0 z1 z2 pw ka K _ _ _ _ l _ sq r hK hl hsq S A hS
  refine ⟨fun cu => ?_, fun σ fi rt => ?_⟩
  · obtain ⟨σ, ok, rt⟩ := (lc ka K l sq r hK hl hsq).1 S A hS cu
    refine ⟨fun r' A' cu' => ?_, fun k => ?_⟩
    · obtain ⟨τ, ok', rt'⟩ := (lc ka K l sq r' hK hl hsq).1 S A' hS cu'
      obtain ⟨π, hπ⟩ := (k0 ka K l sq r hK hl hsq σ).2.1 r' τ
      obtain ⟨z, hz, e⟩ := z1 ka K l sq r hK hl hsq 2 (Fin.cons r fun _ => r') (Fin.cons σ fun _ => τ) (Fin.cons ok fun _ => ok')
      have o : ∀ g, σ.ρ g = 1 → τ.ρ g = 1 → π.ρ g = 1 := fun g a b => Units.ext (by rw [hπ, a, b]; simp)
      refine z2 ka K l sq _ hK hl hsq S _ π z hS hz (by rw [o z (e 0) (e (Fin.succ 0))]; exact hasFiniteOrderEigenvalues_one) fun V hV =>
        ⟨fun s hs g hg => o g ((rt V hV).1 s hs g hg) ((rt' V hV).1 s hs g hg), fun s hs g hg => ?_⟩
      rw [Sat.mul, ← (rt V hV).2 s hs g hg, ← (rt' V hV).2 s hs g hg]
      refine roots_of _ _ (fun h => ?_) fun n _ => ?_
      · obtain ⟨a, ha, h⟩ := Multiset.mem_bind.1 h
        obtain ⟨b, hb, h⟩ := Multiset.mem_map.1 h
        rcases mul_eq_zero.1 h with rfl | rfl
        exacts [nz _ ha, nz _ hb]
      · rw [← map_pow, hπ]
        refine (finProdFinEquiv.symm.sum_comp fun a => Matrix.kroneckerMap (· * ·) (σ.ρ _).val (τ.ρ _).val a a).trans ((Matrix.trace_kronecker _ _).trans ?_)
        simp only [map_pow, Units.val_pow_eq_pow_val, tr_pow, Multiset.map_bind, Multiset.sum_bind, Multiset.map_map, Function.comp_def, mul_pow,
          Multiset.sum_map_mul_left, Multiset.sum_map_mul_right]
    · obtain ⟨z, hz, e⟩ := z1 ka K l sq r hK hl hsq 1 (fun _ => r) (fun _ => σ) fun _ => ok
      have q : ∀ Φ : Multiset (LadicAlgebraicClosure₂ l) → Multiset (LadicAlgebraicClosure₂ l), (∃ (n : ℕ) (τ : Gal K l n), ∀ g, (σ.ρ g = 1 → τ.ρ g = 1) ∧
          (τ.ρ g).val.charpoly.roots = Φ (σ.ρ g).val.charpoly.roots) → Isb sq S fun V : P ka K => Φ (A V) := fun Φ ⟨n, τ, h⟩ =>
        z2 ka K l sq _ hK hl hsq S _ τ z hS hz (by rw [(h z).1 (e 0)]; exact hasFiniteOrderEigenvalues_one) fun V hV =>
          ⟨fun s hs g hg => (h g).1 ((rt V hV).1 s hs g hg), fun s hs g hg => by rw [(h _).2, (rt V hV).2 s hs g hg]⟩
      obtain ⟨a, b⟩ := pw ka K l sq r hK hl hsq σ k
      exact ⟨q (fun a => (a.powersetCard k).map Multiset.prod) a, q (sym k) b⟩
  · obtain ⟨z, hz, -⟩ := z1 ka K l sq r hK hl hsq 0 (fun _ => r) (fun _ => σ) fun i => i.elim0
    have : Finite σ.ρ.range := fi.to_subtype
    have e : σ.ρ z ^ Nat.card σ.ρ.range = 1 := congrArg Subtype.val (pow_card_eq_one' (x := (⟨σ.ρ z, z, rfl⟩ : σ.ρ.range)))
    exact z2 ka K l sq r hK hl hsq S A σ z hS hz ((hasFiniteOrderEigenvalues_pow_iff _ Nat.card_pos).1 (e ▸ hasFiniteOrderEigenvalues_one)) rt
end PadicSections.G.PurityGeneralLinear
