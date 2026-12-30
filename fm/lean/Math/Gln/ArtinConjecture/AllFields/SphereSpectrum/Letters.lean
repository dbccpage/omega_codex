import Gln.ArtinConjecture.AllFields.SphereSpectrum.LetterDefs
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Letters.Adapted
import Gln.ArtinConjecture.AllFields.SphereSpectrum.Letters.CompatibleSections
import Gln.ArtinConjecture.AllFields.BaseChange.Towers.UnitsKummerClasses
import Gln.ArtinConjecture.AllFields.CharacterSpaces.Completion
import Gln.ArtinConjecture.AllFields.GammaSpaces.CyclicTower.Defs
noncomputable section
namespace ArtinAllFields.SphereSpectrum
open ArtinSoluble Fld BaseChange₃
variable {p N : ℕ} [Fact p.Prime] {E : ImagQuad p} {O R : Type} [CommRing O] [IsCoef p O] [CommRing R]

theorem exists_letters [IsLocalRing R] {Pa : CyclicPatchedModules.Patched E O} (H : Pa.Imports) {L : ℕ → Fld E} {S : (L 0).Lev} {ψ : (L 0).G → ℤ_[p]}
    {ψ' : ∀ k, (L k).G → ℤ_[p]} (h : ∀ k, IsLayer ψ k (ψ' k)) {x : Pt O (S.Tor (N + 1)) R} (t : IsTowerFor ψ (x.map (IsLocalRing.residue R))) (n : ℕ)
    (one : ∃ g, ψ g = 1 := by exact ⟨_, by assumption⟩) :
    ∃ W : Letters (fun k => (h k).le) S (N + 1) n, ∀ k ≤ n, Pa.IsAdapted (.id _) (bc x (h k).le).centre (bc x (h k).le).centre (W.word O k) := by
  have cen (k) : (bc (x.map (IsLocalRing.residue R)) (h k).le).centre = (bc x (h k).le).centre := Pt.centre_map (bc x (h k).le) (IsLocalRing.residue R)
  simp only [← cen]
  clear cen
  generalize x.map (IsLocalRing.residue R) = x at t
  have hU (k) := hypU_of_full (t.layer _ _ _ (h k)).2.2.1.toFull
  have eis : S.eis O _ ≤ (x.pull (S.toTor S _ le_rfl)).centre := (t.layer _ _ _ (h 0)).2.2.2.eis_le
  rw [Lev.toTor_self, Pt.pull_id] at eis
  have ker : S.eis O _ ≤ RingHom.ker x := eis.trans (Ideal.comap_mono IsLocalRing.maximalIdeal_eq_bot.le)
  have : CharP (IsLocalRing.ResidueField R) p := (CharP.charP_iff_prime_eq_zero Fact.out).2 (by simpa using ker Lev.p_mem_eis)
  obtain ⟨φ, hφ, dv, m, ad⟩ := t.probe (n + 1)
  have h0 : bar φ ≠ 0 := fun z => by
    obtain ⟨g, one⟩ := one
    simpa [one, show PadicInt.toZMod (φ g) = 0 from congrFun z g] using map_dvd PadicInt.toZMod (dv g)
  obtain ⟨Φ, hΦ⟩ := LeadingCoefficient₂.exists_lifts h t.hom hU n
  obtain ⟨q, hq⟩ := (mul_right_injective₀ (pow_ne_zero n (NeZero.ne (p : ℤ_[p])))).hasLeftInverse
  obtain ⟨f, hf⟩ := S.mem_homs_iff.1 hφ
  let P (c : S.LevelClassGroup) (j) := (PadicInt.toZMod (Ring.choose (q (f c).toAdd) (LeadingCoefficient₂.ord hφ x j)), (S.emb j (Φ c))⁻¹)
  suffices ∀ k, ∃ l : (S.above (h k).le).LevelClassGroup → Fin (N + 1) → ZMod p × (S.above (h k).le).Tor (N + 1), Continuous l ∧ (k ≤ n →
      (∀ c j, P (downCl (fun k => (h k).le) S n k c) j = ((l c j).1, layerTorusNorm (fun k => (h k).le) S _ n k (l c j).2)) ∧
      Pa.IsAdapted (.id _) (bc x (h k).le).centre (bc x (h k).le).centre (.ofFn fun j c => (l c j).1.val • Iwasawa.of O (l c j).2)) by
    choose l c a using this
    exact ⟨⟨P, l, c, fun k le => (a k le).1⟩, fun k le => (a k le).2⟩
  intro k
  by_cases le : k ≤ n
  swap; exact ⟨fun _ => 1, continuous_const, le.elim⟩
  replace dv (g) := ((h k).mem_iff g).trans (dvd_iff_dvd_of_dvd_sub ((pow_dvd_pow _ (by omega : k ≤ n + 1)).trans (dv g))).symm
  choose φ' e using fun g : (L k).G => (dv ⟨g, (h k).le g.2⟩).1 g.2
  have lay : IsLayer φ k φ' := ⟨(h k).le, dv, fun g => (e g).symm⟩
  obtain ⟨hφ', h0', -⟩ := lay.spec hφ h0
  have sh := LeadingCoefficient₂.sharp hφ' h0' (ad _ k (by omega) φ' lay)
  rw [LeadingCoefficient₂.ord_layer hφ h0 lay hφ' (hU 0) (hU k) eis] at sh
  obtain ⟨s, cs, hs⟩ := hΦ k le
  let l (c) (j) := (PadicInt.toZMod (Ring.choose (φ' ((S.above (h k).le).out c)) (LeadingCoefficient₂.ord hφ x j)), ((S.above (h k).le).emb j (s c))⁻¹)
  have ct : Continuous (PadicInt.toZMod (p := p)) :=
    have := UnitsAndCharacters.isFiniteZpModule_zmod (p := p) p
    IsFiniteZpModule.continuous (PadicInt.toZMod (p := p)).toAddMonoidHom.toMultiplicative
  have cl (j) : Continuous (l · j) := (ct.comp (LeadingCoefficient₂.isFn_choose hφ' _).continuous).prodMk (((S.above (h k).le).emb j).continuous.comp cs).inv
  refine ⟨l, continuous_pi cl, fun _ => ⟨fun c j => ?_,
    LeadingCoefficient₂.adapted (H.katz_zeta (t.layer _ _ _ (h k)).2.2.1.toFull) sh (fun j => LeadingCoefficient₂.isFn_choose hφ' _) (fun j => LeadingCoefficient₂.isLetter_mk (cl j)) fun j c => ?_⟩⟩
  · have K (g) : q (f (downCl (fun k => (h k).le) S n k ((S.above (h k).le).toCl g))).toAdd = φ' g := by
      refine Eq.trans (congrArg q ?_) (hq _)
      dsimp only
      rw [← pow_sub_mul_pow _ le, mul_assoc, ← e, hf, ← Nat.cast_pow, ← nsmul_eq_mul, ← toAdd_pow, ← map_pow]
      refine congrArg (fun c : S.LevelClassGroup => (f (c ^ p ^ (n - k))).toAdd) ?_
      exact congrArg S.toCl (Subtype.ext (by simp))
    specialize K ((S.above (h k).le).out c)
    rw [Lev.toCl_out] at K
    refine Prod.ext (by simp only [P, l, K]) ((congrArg (fun a => (S.emb j a)⁻¹) (hs c).1).trans ?_)
    simp only [l, layerTorusNorm, map_inv, Lev.torMap_emb, map_pow, inv_pow]
  have K : (bc x (h k).le).chr ((S.above (h k).le).emb j (s c)) = (bc x (h k).le).chr ((S.above (h k).le).emb j ((S.above (h k).le).sec c)) := by
    have := Lev.IU_le_ker_iff.1 ((Lev.IU_le_eis_ideal j).trans ker) _ (S.mem_U.2 ((map_div S.art _ _).trans (div_eq_one.2 (hs c).2)))
    simp only [map_div, map_pow, div_eq_one, Pt.chr_pull, Lev.torMap_emb] at this ⊢
    exact Units.ext ((iterateFrobenius _ p (n - k)).injective (congrArg Units.val this))
  rw [map_nsmul, nsmul_eq_mul, mul_comm, ZMod.natCast_val, ← padicIntHom_unique ((ZMod.castHom dvd_rfl _).comp PadicInt.toZMod)]
  simp only [l, ← Pt.coe_chr, map_inv, K]
  rfl

theorem exists_lattice {Γ : Type} [CommGroup Γ] [TopologicalSpace Γ] [IsFiniteZpModule p Γ] (c : Γ →ₜ* Γ) {n : ℕ} (h : ∀ t, c^[p ^ n] t = t) :
    ∃ (s : ℕ) (ν : GammaSpaceModel.Lat (Fin s) (p ^ n) →* Γ), DenseRange ν ∧ ∀ t, c (ν t) = ν (GammaSpaceModel.Lat.rot _ _ (.ofAdd 1) t) := by
  obtain ⟨s, hs⟩ := IsFiniteZpModule.fg (G := Γ)
  let ν : GammaSpaceModel.Lat (Fin s.card) (p ^ n) →* Γ :=
    .mk' (fun a => ∏ x : ZMod (p ^ n), ∏ i, c^[x.val] (s.equivFin.symm i) ^ (a x i).toAdd) (by simp [zpow_add, Finset.prod_mul_distrib])
  refine ⟨_, ν, hs.mono ((Subgroup.closure_le ν.range).2 fun g m => ?_), fun a => ?_⟩
  · exact ⟨fun x i => .ofAdd (if i = s.equivFin ⟨g, m⟩ then if x = 0 then 1 else 0 else 0), by simp [ν]⟩
  refine (map_prod c _ _).trans (Fintype.prod_equiv (.addRight 1) _ _ fun x => ?_)
  have K (t) : c^[(x + 1).val] t = c (c^[x.val] t) := by
    rw [show x + 1 = (x.val + 1 : ℕ) by simp, ZMod.val_natCast, Function.IsPeriodicPt.iterate_mod_apply (h t), Function.iterate_succ_apply']
  simp [K, GammaSpaceModel.Lat.rot]

theorem T_taylor [CA.IsCNL R] [PComplete p R] {D : Ends E O} {Th : Theory E O} (g : D.Gives Th) (hD : D.PartI) (hT : Th.ComplexesTheorems) {F : Fld E} {S : F.Lev}
    (hS : S.Large) {x : Pt O (S.Tor (N + 1)) R} (seed : S.IsSeedPt x.centre) : Th.T x.taylor = D.hat D.e₀ x.taylor := by
  rw [show x.centre = x.taylor.centre by ext; simp [Iwasawa.isUnit_iff]] at seed
  exact (AdicCompletionLimits.hat_eq_of_artinian _ seed fun C _ _ _ q hq =>
    (g.T_eq hS _ hq).symm.trans ((hT.atLevel hS N).T_map _ q (.of_complete seed) (AdicCompletionLimits.near_of_nil hq))).symm

end ArtinAllFields.SphereSpectrum
