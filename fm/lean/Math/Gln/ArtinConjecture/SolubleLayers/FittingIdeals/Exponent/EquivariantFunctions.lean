import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent.RamifiedCharacter
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent.Corestriction
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent.LocalOperator
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Tower.AnticyclotomicLayers
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Points.GrunwaldWang
noncomputable section
namespace ArtinSoluble.R.Exponent
open Setting DiscreteCohomology
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B : D.Layer}
  {A V : Type} [Ring A] [AddCommGroup V] [Module A V] {ρ : Representation A D.GK V}

theorem exists_large (hB : T.Bot B) (L : D.Layer) (n : ℕ) :
    ∃ g ∈ L.U, ∃ B', T.Ext (pPlaces p) B B' ∧ g ^ p ^ n ∉ B'.U := by
  have hZ : IsPrimeSet D.Kc (pPlaces p ∪ T.Φ) :=
    (isLevel_pPlaces _).toIsPrimeSet.union ⟨T.cStable.isStable T.primeSet.stable, T.primeSet.finite⟩
  obtain ⟨q, ov, -, good, av, -, -, hφ⟩ :=
    D.plenty_good.exists_prime le_rfl (hZ.mono D.setting_le_conjugationFixedField) (one_mem _) L.U
  obtain ⟨f, -, hf⟩ := q.w.exists_unramChar D.K
  obtain ⟨ν, C, ac, hC, hν⟩ := LayerTower.exists_char (n := n + 1) rfl hZ (.inr good) (by simpa using av 1)
    (.comp ⟨(PadicInt.toZModPow (n + 1)).toAddMonoidHom.toMultiplicative,
      LayerTower.continuous_toZModPow (n + 1)⟩ f)
  refine ⟨q.φ, by simpa using hφ, B ⊓ C, ⟨hB.inf_isAnticyclotomic ac.isAnticyclotomic fun w hw x hx =>
    ac.split w (.inr hw) ⟨w.I_le_D hx.1, B.le_Kω (hB.unram w hw hx)⟩, inf_le_left,
    fun v hv x hx => ⟨hx.2, ac.split v (.inl hv) ⟨hx.1, B.le_Kω hx.2⟩⟩⟩, fun H => ?_⟩
  have a := ((hC (⟨q.φ, ov.isFrob.mem⟩ ^ p ^ n)).1 H.2).2
  rw [map_pow, hν _ ov.isFrob.mem_D] at a
  change p ^ n • PadicInt.toZModPow (n + 1) (f _).toAdd = 0 at a
  rw [hf _ ov.isFrob, toAdd_ofAdd, map_one, nsmul_one, ZMod.natCast_eq_zero_iff,
    Nat.pow_dvd_pow_iff_le_right (Fact.out : p.Prime).one_lt] at a
  omega

abbrev GaloisGroupKc (D : Setting p) : Type := D.Kc.toSubgroup

def inc : D.GK →* GaloisGroupKc D := Subgroup.inclusion D.setting_le_conjugationFixedField
def cj (d : GaloisGroupKc D) (x : D.GK) : D.GK := D.conjGaloisGroupK d (D.basicData_Kc_le_F d.2) x
@[simp] theorem coe_inc (x : D.GK) : (inc x : 𝔾 p) = x := rfl
@[simp] theorem coe_conjAction_galoisGroupK (d : GaloisGroupKc D) (x : D.GK) : (cj d x : 𝔾 p) = d * x * (d : 𝔾 p)⁻¹ := rfl
theorem inclusion_conjAction_galoisGroupK (d : GaloisGroupKc D) (x : D.GK) : inc (cj d x) = d * inc x * d⁻¹ := rfl

def grp (L : D.Layer) : Subgroup (GaloisGroupKc D) := L.U.toSubgroup.subgroupOf _
instance (L : D.Layer) : (grp L).Normal := ⟨fun _ h g => L.conj_mem g g.2 _ h⟩
instance (L : D.Layer) : (grp L).FiniteIndex := by unfold grp; infer_instance

def IsEquivariantFor (ρ : Representation A D.GK V) (B : D.Layer) (f : GaloisGroupKc D → V) : Prop :=
  ∀ b : D.GK, (b : 𝔾 p) ∈ B.U → ∀ d, f (inc b * d) = ρ b (f d)

theorem IsEquivariantFor.inv {f} (hf : IsEquivariantFor ρ B f) (tr : TrivialOn ρ (B ⊓ D.layerK1).U) :
    ∀ n ∈ grp (B ⊓ D.layerK1), ∀ d, f (n * d) = f d := fun n hn d =>
  (hf ⟨n, B.le_K hn.1⟩ hn.1 d).trans (tr ⟨n, B.le_K hn.1⟩ hn _)

theorem IsEquivariantFor.smul {f} (hf : IsEquivariantFor ρ B f) {B' B'' : D.Layer} (l : B'' ≤ B) (l' : B'' ≤ B')
    (ν : GaloisGroupKc D ⧸ grp B' → ℤ) : IsEquivariantFor ρ B'' fun d => ν d • f d := fun b hb d => by
  simp [hf b (l hb), (QuotientGroup.eq_one_iff (N := grp B') (inc b)).2 (l' hb)]

theorem exists_cocycle (hV : ∀ v : V, p • v = 0) (hB : T.Bot B) (tr : TrivialOn ρ (B ⊓ D.layerK1).U)
    {f} (hf : IsEquivariantFor ρ B f) (U : LimitField p) {ι : Type} [Finite ι] (x : ι → D.GK)
    (hx : ∀ i, (x i : 𝔾 p) ∈ (B ⊓ D.layerK1).U) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ u ∈ Z1p ρ B'.U, u ∈ Z1 ρ B.U ∧ (∀ i d, u (cj d (x i)) = 0) ∧
      ∃ τ : D.GK, (τ : 𝔾 p) ∈ U ⊓ (B ⊓ D.layerK1).U ∧ ∀ d, u (cj d τ) = f d := by
  set L := B ⊓ D.layerK1
  obtain ⟨χ, ⟨mul, ⟨W, hW⟩, B', e, lev⟩, kill, τ, hτ, one, zero⟩ :=
    exists_ramified_killing hB L (U ⊓ L.U) (fun i => (x i : 𝔾 p)) hx
  obtain ⟨h, h1, h2, h3⟩ := exists_cores (p := p ^ 1) (by simpa using hV) (grp L) (fun d => χ d)
    (fun a ha b hb => mul a ha b hb) f (hf.inv tr)
  have co : ∀ a b : D.GK, (a : 𝔾 p) ∈ B.U → h (inc (a * b)) = h (inc a) + ρ a (h (inc b)) :=
    fun a b ha => h1 (inc a) (inc b) (ρ a).toAddMonoidHom (hf a ha)
  obtain ⟨W', l, n⟩ := LimitField.exists_normal_le (W ⊓ L.U)
  have z : (fun a => h (inc a)) ∈ Z1 ρ B.U := ⟨⟨⟨W', n⟩, fun a u ha _ hu => by
    beta_reduce
    rw [co a u ha, h2 (inc u) (l hu).2 fun d => hW _ (l (n.conj_mem _ hu d)).1]; simp⟩,
    fun a b ha _ => co a b ha⟩
  refine ⟨B', e, _, ⟨Z1_anti e.le z, fun w hw g hg hb => ?_⟩, z, fun i d => ?_, ⟨τ, L.le_K hτ.2⟩, hτ,
    h3 (inc ⟨τ, L.le_K hτ.2⟩) hτ.2 one fun d hd => zero d hd⟩
  · exact h2 _ (hB.over_K1.unram w hw ⟨hg, e.le hb⟩) fun d =>
      lev (d.1 • w) (by simpa) _ (by simpa) (B'.conj_mem d d.2 _ hb)
  · refine h2 _ (L.conj_mem d d.2 _ (hx i)) fun d' => ?_
    simpa [mul_assoc] using kill i _ (d' * d).2

theorem exists_pow_mem (L : D.Layer) {g : 𝔾 p} (hg : g ∈ D.Kω) : ∃ n, g ^ p ^ n ∈ L.U := by
  obtain ⟨n, hn⟩ := Layer.isPGroup_ker (le_top (a := L)) ⟨L.toGal ⟨g, D.Kω_le_K hg⟩, by simpa⟩
  exact ⟨n, (L.toGal_eq_one (g := ⟨g, D.Kω_le_K hg⟩ ^ p ^ n)).1 (by rw [map_pow]; exact congr($hn.1))⟩

theorem exists_free (hV : ∀ v : V, p • v = 0) (hB : T.Bot B) (tr : TrivialOn ρ (B ⊓ D.layerK1).U)
    {f} (hf : IsEquivariantFor ρ B f) (U : LimitField p) {ι : Type} [Finite ι] (x : ι → D.GK)
    (hx : ∀ B', T.Ext (pPlaces p) B B' → ∀ i, (x i : 𝔾 p) ∈ (B' ⊓ D.layerK1).U) :
    ∃ B', T.Ext (pPlaces p) B B' ∧ ∃ u ∈ Z1p ρ B'.U, (∀ i d, u (cj d (x i)) = 0) ∧
      ∃ y : D.GK, (y : 𝔾 p) ∈ T.H1 ∧ ∀ d, (cj d y : 𝔾 p) ∈ U ∧ u (cj d y) = f d := by
  obtain ⟨g, hg, B₁, e₁, out⟩ := exists_large hB (B ⊓ D.layerK1) 0
  lift g to D.GK using B.le_K hg.1
  obtain ⟨n, hn⟩ := exists_pow_mem B₁ (B.le_Kω hg.1)
  obtain ⟨ν, hν⟩ := exists_primitive_smul hV (inc g : GaloisGroupKc D ⧸ grp B₁) (n := n)
    (fun H => out (by rw [pow_zero, pow_one]; exact (QuotientGroup.eq_one_iff (inc g)).1 H))
    ((QuotientGroup.eq_one_iff (inc g ^ p ^ n)).2 hn)
  obtain ⟨W, l, nW⟩ := U.exists_normal_le
  have tr₁ : TrivialOn ρ (B₁ ⊓ D.layerK1).U := fun a h => tr a ⟨e₁.le h.1, h.2⟩
  obtain ⟨B', e, u, hu, z, kill, τ, hτ, val⟩ :=
    exists_cocycle hV e₁.bot tr₁ (hf.smul e₁.le le_rfl ν) W x (hx B₁ e₁)
  have yL : ((g * τ * g⁻¹ * τ⁻¹ : D.GK) : 𝔾 p) ∈ (B₁ ⊓ D.layerK1).U :=
    mul_mem (Layer.conj_mem _ g.1 (D.setting_le_conjugationFixedField g.2) _ hτ.2) (inv_mem (x := τ.1) hτ.2)
  refine ⟨B', e₁.trans e, u, hu, kill, g * τ * g⁻¹ * τ⁻¹,
    ⟨Tower.mem_H.2 fun B h => h.bottom.isAnticyclotomic.abelian g g.2 τ τ.2, yL.2⟩, fun d =>
    ⟨l (nW.conj_mem _ (mul_mem (nW.conj_mem _ hτ.1 g) (inv_mem (x := τ.1) hτ.1)) d), ?_⟩⟩
  have m := Layer.conj_mem _ d.1 d.2 _ yL
  have a := z.2 (cj d (g * τ * g⁻¹ * τ⁻¹)) (cj d τ) m.1 (B₁.conj_mem d d.2 _ hτ.2.1)
  have f2 : f (d * inc g) = f d := by
    simpa using hf.inv tr _ (Subgroup.Normal.conj_mem inferInstance (inc g) hg d) d
  rw [show cj d (g * τ * g⁻¹ * τ⁻¹) * cj d τ = cj (d * inc g) τ by ext; simp [mul_assoc],
    tr₁ _ m, val, val, f2, QuotientGroup.mk_mul, hν, add_comm] at a
  exact (add_right_cancel a).symm

end ArtinSoluble.R.Exponent
