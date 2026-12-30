import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
namespace ArtinSoluble.L.CharacterCase
open IsLocalRing
variable {Γ A R M m n : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [CommRing A] [CA.IsCNL A] [CommRing R] [CA.IsCNL R] [Fintype n]

theorem mem_of_presents [Algebra A R] [AddCommGroup M] [Module R M] [Module A M] [IsScalarTower A R M] {ρ : MatRep Γ Unit R} {D : Matrix m n R} {u}
    (P : Presents (ρ.cocycleFam A ∅) D u) {h} (a : IsContCocycle R (ρ.tensor M) ∅ h) : h ∈ ρ.cocycleFam A ∅ M := by
  classical
  let r : m ⊕ Γ → n → R := Sum.elim D fun g => u g ()
  let y : m ⊕ Γ → M := Sum.elim 0 fun g => h g ()
  have sp j : ∃ c, Finsupp.linearCombination R r c = Pi.single j 1 := by
    let V := LinearMap.range (Finsupp.linearCombination R r)
    have z i : ∑ j, r i j • V.mkQ (Pi.single j 1) = 0 := by
      simp only [← map_smul, ← map_sum]
      exact (Submodule.Quotient.mk_eq_zero _).2 ⟨.single i 1, by ext; simp [Pi.single_apply]⟩
    exact (Submodule.Quotient.mk_eq_zero V).1 (congrFun ((P (_ ⧸ V)).injOn (x₁ := fun j => V.mkQ (Pi.single j 1)) (funext fun i => z (.inl i)) (x₂ := 0)
      (funext fun _ => by simp [mvec]) (funext₂ fun g _ => (z (.inr g)).trans (by simp [mvec]))) j)
  choose c hc using sp
  obtain ⟨N, fg, mem, cont⟩ := a.cont.map (LinearMap.proj (R := R) (φ := fun _ => M) ())
  let x j := Finsupp.linearCombination R y (c j)
  have key i : ∑ j, r i j • x j = y i := by
    have md (k : ℕ) : ∑ j, r i j • x j - y i ∈ Ring.jacobson R ^ k • N := by
      set V := Ring.jacobson R ^ k • N
      have b := a.map (π' := ρ.tensor (M ⧸ V)) (V.mkQ.compLeft Unit) fun g x => funext fun i => map_sum V.mkQ (fun j => ρ g i j • x j) .univ
      obtain ⟨w, w0, e⟩ := (P (M ⧸ V)).surjOn (a := fun g i => V.mkQ (h g i)) ⟨b.mul, .of_isLocallyConstant ((IsLocallyConstant.iff_eventually_eq _).2 fun g =>
        (cont k g).mono fun _ m => funext fun _ => (Submodule.Quotient.eq V).2 m), nofun⟩
      have E : Fintype.linearCombination R w ∘ r = V.mkQ ∘ y := by
        ext (i | g); exacts [congrFun w0 i, congrFun₂ e g ()]
      have X j : V.mkQ (x j) = w j := by rw [Finsupp.apply_linearCombination, ← E, ← Finsupp.apply_linearCombination, hc]; simp
      refine (Submodule.Quotient.eq V).1 (.trans ?_ (congrFun E i))
      exact (map_sum V.mkQ _ _).trans (Finset.sum_congr rfl fun j _ => by rw [map_smul, X])
    have := Module.Finite.iff_fg.2 fg
    rw [ringJacobson_eq_maximalIdeal] at md
    exact sub_eq_zero.1 (congrArg Subtype.val (IsHausdorff.haus' (I := maximalIdeal R) (⟨_, Submodule.smul_le_right (md 0)⟩ : N)
      fun k => SModEq.zero.2 ((Submodule.mem_smul_top_iff ..).2 (md k))))
  rw [← show (fun g => mvec (u g) x) = h from funext₂ fun g _ => key (.inr g)]
  exact (P M).mapsTo (funext fun i => key (.inl i))

theorem locDet_extend {ι : Type} [Fintype ι] [DecidableEq ι] {ρ : MatRep Γ Unit A} {d : (Option ι → _) → A} (h : C.Gal.IsLocDet A ρ d) (j : A →+* R)
    [l : IsLocalHom j] : C.Gal.IsLocDet R (ρ.map j) (j ∘ d) := by
  let _ := j.toAlgebra
  have : IsLocalHom (algebraMap A R) := l
  obtain ⟨n, _, _, D, u, Q, k⟩ := h.base_local R
  refine ⟨n, _, _, D, u, fun M _ m m' t => ?_, k⟩
  obtain rfl : m = m' := Module.ext' _ _ fun r x => by simpa only [smul_eq_mul, mul_one, m.one_smul] using t.1 r 1 x
  let _ := Module.compHom M (algebraMap A R)
  have : IsScalarTower A R M := .of_algebraMap_smul fun _ _ => rfl
  convert Q M using 1
  exact Set.ext fun h => ⟨mem_of_presents Q, fun a => ⟨a.mul, a.cont.extend (IsCont.jacobson_le _), nofun⟩⟩

end ArtinSoluble.L.CharacterCase
