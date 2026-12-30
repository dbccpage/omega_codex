import Gln.ArtinConjecture.AllFields.Chains.PoincareDuality.Defs
noncomputable section
open NumberField MulAction Pointwise
namespace ArtinAllFields.Ch.PD.ArithmeticLattices
variable {K : Type} [Field K] [NumberField K] {N : ℕ} {Δ : Subgroup (GeneralLinearOver K N)} {Λ Λ' : Submodule ℤ (Fin N → K)}

def Full (Λ : Submodule ℤ (Fin N → K)) : Prop := ∀ v, ∃ m : ℕ, m ≠ 0 ∧ m • v ∈ Λ

theorem mem_smul {g : GeneralLinearOver K N} {v} : v ∈ g • Λ ↔ g⁻¹ • v ∈ Λ := Set.mem_smul_set_iff_inv_smul_mem (a := g) (A := (Λ : Set (Fin N → K)))

theorem le_stab : Δ ≤ stabilizer (GeneralLinearOver K N) Λ ↔ ∀ γ ∈ Δ, ∀ v ∈ Λ, γ • v ∈ Λ :=
  ⟨fun h γ m v hv => (mem_stabilizer_iff.1 (h m)).le ⟨v, hv, rfl⟩, fun h γ m => Submodule.ext fun v =>
    mem_smul.trans ⟨fun k => by simpa using h γ m _ k, h _ (inv_mem m) v⟩⟩

theorem Full.den (h : Full Λ) (f : Λ'.FG) : ∃ m : ℕ, m ≠ 0 ∧ ∀ v ∈ Λ', m • v ∈ Λ := by
  choose m m0 h using h
  obtain ⟨s, rfl⟩ := f
  refine ⟨∏ v ∈ s, m v, Finset.prod_ne_zero_iff.2 fun v _ => m0 v, ?_⟩
  refine (Submodule.span_le (p := Λ.comap ((∏ v ∈ s, m v) • LinearMap.id))).2 fun v hv => ?_
  obtain ⟨c, e⟩ := Finset.dvd_prod_of_mem m hv
  show (∏ v ∈ s, m v) • v ∈ Λ
  rw [e, mul_nsmul]; exact nsmul_mem (h v) c

theorem Full.between (h : Full Λ) (f : Λ'.FG) : (Set.Icc Λ Λ').Finite := by
  have := Module.Finite.iff_fg.2 (f.map Λ.mkQ)
  have : Finite (Λ'.map Λ.mkQ) := Module.finite_of_fg_torsion _ (by
    rintro ⟨_, v, hv, rfl⟩
    obtain ⟨m, m0, k⟩ := h v
    refine ⟨⟨m, mem_nonZeroDivisors_of_ne_zero (mod_cast m0)⟩, Subtype.ext ?_⟩
    exact (Submodule.Quotient.mk_eq_zero Λ (x := (m : ℤ) • v)).2 (by rwa [natCast_zsmul]))
  refine .of_injOn (f := fun M => (M.map Λ.mkQ : Set (_ ⧸ Λ))) (fun M m => ?_) (fun M m M' m' e => ?_)
    (Set.Finite.finite_subsets (a := (Λ'.map Λ.mkQ : Set (_ ⧸ Λ))) this)
  · exact Submodule.map_mono m.2
  · have := congrArg (Submodule.comap Λ.mkQ) (SetLike.coe_injective e)
    rwa [Submodule.comap_map_mkQ, Submodule.comap_map_mkQ, sup_eq_right.2 m.1, sup_eq_right.2 m'.1] at this

theorem relIndex_iff {G Y : Type} [Group G] [MulAction G Y] {H : Subgroup G} {y : Y} : (stabilizer G y).relIndex H ≠ 0 ↔ (orbit H y).Finite := by
  rw [show (stabilizer G y).relIndex H = _ from index_stabilizer H y]
  exact ⟨Set.finite_of_ncard_ne_zero, fun h => Set.ncard_ne_zero_of_mem (mem_orbit_self y) h⟩

theorem relIndex_stab (f : Λ.FG) (h : Full Λ) (f' : Λ'.FG) (h' : Full Λ') : (stabilizer (GeneralLinearOver K N) Λ').relIndex (stabilizer (GeneralLinearOver K N) Λ) ≠ 0 := by
  obtain ⟨m, m0, a⟩ := h'.den f
  obtain ⟨n, n0, b⟩ := h.den f'
  have : Full (Λ.map (m • LinearMap.id)) := fun v =>
    let ⟨k, k0, c⟩ := h v; ⟨m * k, mul_ne_zero m0 k0, _, c, (mul_smul m k v).symm⟩
  refine relIndex_iff.2 ((this.between (f.map ((n : K)⁻¹ • LinearMap.id))).subset ?_)
  rintro _ ⟨⟨g, hg⟩, rfl⟩
  constructor <;> rintro _ ⟨v, hv, rfl⟩
  · show m • v ∈ g • Λ'
    rw [mem_smul, smul_comm]; exact a _ (le_stab.1 le_rfl _ (inv_mem hg) v hv)
  · refine ⟨_, le_stab.1 le_rfl _ hg _ (b v hv), ?_⟩
    show (n : K)⁻¹ • g • n • v = g • v
    rw [smul_comm g n, ← Nat.cast_smul_eq_nsmul K, inv_smul_smul₀ (mod_cast n0)]

variable (K N) in
def std : Submodule ℤ (Fin N → K) := LinearMap.range ((algebraMap (𝓞 K) K).toAddMonoidHom.toIntLinearMap.compLeft (Fin N))

theorem mem_std {v} : v ∈ std K N ↔ ∀ i, IsIntegral ℤ (v i) :=
  ⟨by rintro ⟨x, rfl⟩ i; exact (x i).2, fun h => ⟨fun i => ⟨_, h i⟩, rfl⟩⟩

theorem fg_std : (std K N).FG := Submodule.fg_range _

theorem full_std : Full (std K N) := fun v => by
  classical
  obtain ⟨m, m0, h⟩ := exists_integral_multiples ℤ ℚ (Finset.univ.image v)
  have : m • v ∈ std K N := mem_std.2 fun i => h _ (by simp)
  refine ⟨m.natAbs, by simpa, ?_⟩
  rw [← natCast_zsmul, ← Int.sign_mul_self_eq_natAbs, mul_smul]; exact Submodule.smul_mem _ _ this

theorem stab_std : stabilizer (GeneralLinearOver K N) (std K N) = (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 K) K)).range := by
  refine le_antisymm (fun g hg => ?_) (le_stab.2 ?_)
  · have k (g) (hg : g ∈ stabilizer (GeneralLinearOver K N) (std K N)) : ∃ A, (algebraMap (𝓞 K) K).mapMatrix A = g.1 := by
      have this (i j) : IsIntegral ℤ (g.1 i j) := by
        simpa [Units.smul_def] using mem_std.1 (le_stab.1 le_rfl g hg (Pi.single j 1) (mem_std.2 fun k => by
          rw [Pi.single_apply]; split_ifs; exacts [isIntegral_one, isIntegral_zero])) i
      exact ⟨.of fun i j => ⟨_, this i j⟩, rfl⟩
    obtain ⟨A, a⟩ := k g hg
    obtain ⟨B, b⟩ := k _ (inv_mem hg)
    have i : Function.Injective ((algebraMap (𝓞 K) K).mapMatrix (m := Fin N)) := Matrix.map_injective RingOfIntegers.coe_injective
    exact ⟨⟨A, B, i (by rw [map_mul, a, b, map_one, g.mul_inv]), i (by rw [map_mul, a, b, map_one, g.inv_mul])⟩, Units.ext a⟩
  · rintro _ ⟨g, rfl⟩ _ ⟨v, rfl⟩
    exact ⟨g.1.mulVec v, funext ((algebraMap (𝓞 K) K).map_mulVec g.1 v)⟩

theorem arith (f : Λ.FG) (h : Full Λ) : (stabilizer (GeneralLinearOver K N) Λ).Commensurable (Matrix.GeneralLinearGroup.map (algebraMap (𝓞 K) K)).range := by
  rw [← stab_std]; exact ⟨⟨relIndex_stab fg_std full_std f h⟩, ⟨relIndex_stab f h fg_std full_std⟩⟩

theorem Full.smul (h : Full Λ) (g : GeneralLinearOver K N) : Full (g • Λ) := fun v =>
  (h (g⁻¹ • v)).imp fun m k => ⟨k.1, by rw [mem_smul, smul_comm]; exact k.2⟩

theorem fg_smul (h : Λ.FG) (g : GeneralLinearOver K N) : (g • Λ).FG := h.map _

theorem isNeat_comap_conj₂ (h : IsNeat Δ) (γ : GeneralLinearOver K N) : IsNeat (Δ.comap (MulAut.conj γ).toMonoidHom) where
  arith := by
    refine .trans ?_ (arith (fg_smul fg_std γ⁻¹) (full_std.smul γ⁻¹))
    have : stabilizer (GeneralLinearOver K N) (γ⁻¹ • std K N) = (stabilizer (GeneralLinearOver K N) (std K N)).comap (MulAut.conj γ).toMonoidHom := by
      ext g; simp [mul_smul, eq_inv_smul_iff]
    rw [this, stab_std]
    exact ⟨h.arith.1.comap _, h.arith.2.comap _⟩
  neat g m n x (e : g ^ (n + 1) • x = x) := by
    have : (γ * g * γ⁻¹) ^ (n + 1) • γ • x = γ • x → (γ * g * γ⁻¹) • γ • x = γ • x := h.neat _ m n _
    show g • x = x
    simpa [mul_smul, e] using this

theorem exists_lat (h : IsNeat Δ) : ∃ Λ, IsLat Δ Λ := by
  have : Finite (orbit Δ (std K N)) := relIndex_iff.1 (stab_std (K := K) ▸ h.arith.2.relIndex_ne_zero)
  let Λ := ⨆ M : orbit Δ (std K N), M.1
  have m (g) (hg : g ∈ Δ) (v) (hv : v ∈ std K N) : g • v ∈ Λ := Submodule.mem_iSup_of_mem ⟨_, ⟨g, hg⟩, rfl⟩ ⟨v, hv, rfl⟩
  have k (f : Module.End ℤ (Fin N → K)) (h : ∀ g ∈ Δ, ∀ v ∈ std K N, f (g • v) ∈ Λ) : Λ ≤ Λ.comap f :=
    iSup_le (by rintro ⟨_, g, rfl⟩ _ ⟨v, hv, rfl⟩; exact h g g.2 v hv)
  refine ⟨Λ, Submodule.fg_iSup _ ?_, fun a => k ((a : K) • 1) fun g hg v hv => ?_, fun v => (full_std v).imp fun n a => ⟨a.1, ?_⟩,
    fun γ hγ => k (γ.1.mulVecLin.restrictScalars ℤ) fun g hg v hv => ?_⟩
  · rintro ⟨_, g, rfl⟩; exact fg_smul fg_std g.1
  · show (a : K) • g • v ∈ Λ
    rw [← smul_comm g]; exact m g hg _ (mem_std.2 fun i => IsIntegral.mul a.2 (mem_std.1 hv i))
  · simpa only [one_smul] using m 1 (one_mem _) _ a.2
  · show γ • g • v ∈ Λ
    rw [← mul_smul]; exact m _ (mul_mem hγ hg) v hv

end ArtinAllFields.Ch.PD.ArithmeticLattices
