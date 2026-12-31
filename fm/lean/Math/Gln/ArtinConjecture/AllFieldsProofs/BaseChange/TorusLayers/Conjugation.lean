import Gln.ArtinConjecture.AllFieldsProofs.BaseChange.TorusLayers.Components
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TorusHomComponents
open ArtinAllFields ArtinAllFields.BaseChange₃ ArtinSoluble Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {S : F.Lev} {ψ : F.G → ℤ_[p]} {ψ' : F'.G → ℤ_[p]} {n N : ℕ} {g₀ : F.G}

theorem mem_layer (l : IsLayer ψ n ψ') {a : 𝔾 p} (ha : a ∈ F.G) : a ∈ F'.G ↔ (p : ℤ_[p]) ^ n ∣ ψ ⟨a, ha⟩ :=
  l.mem_iff ⟨a, ha⟩

theorem conj_mem_layer (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ') {g a : 𝔾 p} (hg : g ∈ F.G) (ha : a ∈ F'.G) :
    g * a * g⁻¹ ∈ F'.G := by
  have haF : a ∈ F.G := l.le ha
  refine (mem_layer l (mul_mem (mul_mem hg haF) (inv_mem hg))).2 ?_
  rw [show (⟨g * a * g⁻¹, mul_mem (mul_mem hg haF) (inv_mem hg)⟩ : F.G) = ⟨g, hg⟩ * ⟨a, haF⟩ * ⟨g, hg⟩⁻¹ from rfl,
    hom_conj hψ]
  exact (mem_layer l haF).1 ha

theorem pow_mem_layer (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ') (g : F.G) : (g : 𝔾 p) ^ p ^ n ∈ F'.G := by
  have : ((g ^ p ^ n : F.G) : 𝔾 p) ∈ F'.G := (l.mem_iff _).2 (by rw [hom_pow hψ, Nat.cast_pow]; exact dvd_mul_right _ _)
  simpa using this

theorem exists_pow_mul_mem (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ') {g h : F.G} (hd : ψ g ∣ ψ h) :
    ∃ k : ℕ, ((g ^ k)⁻¹ * h : F.G).1 ∈ F'.G := by
  obtain ⟨c, hc⟩ := hd
  refine ⟨(PadicInt.toZModPow n c).val, (l.mem_iff _).2 ?_⟩
  rw [hψ.1, hom_inv hψ, hom_pow hψ, hc]
  have h1 : (p : ℤ_[p]) ^ n ∣ c - ((PadicInt.toZModPow n c).val : ℤ_[p]) := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, map_natCast,
      ZMod.natCast_zmod_val, sub_self]
  convert h1.mul_left (ψ g) using 1
  ring

theorem conjH_iterate (S' : F'.Lev) (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G)
    (hS : ∀ w ∈ S', (g₀ : 𝔾 p) • w ∈ S') {w : Place p} (hw : w ∈ S') {a : 𝔾 p} (ha : a ∈ F'.G) (k : ℕ) :
    (⇑(S'.levelConjugationHom S' g₀ hg))^[k] (S'.loc w a) = S'.loc (((g₀ : 𝔾 p) ^ k) • w) ((g₀ : 𝔾 p) ^ k * a * ((g₀ : 𝔾 p) ^ k)⁻¹) ∧
      ((g₀ : 𝔾 p) ^ k) • w ∈ S' ∧ (g₀ : 𝔾 p) ^ k * a * ((g₀ : 𝔾 p) ^ k)⁻¹ ∈ F'.G := by
  induction k with
  | zero => simp [hw, ha]
  | succ k ih =>
    have e : (g₀ : 𝔾 p) ^ (k + 1) * a * ((g₀ : 𝔾 p) ^ (k + 1))⁻¹ =
        g₀ * ((g₀ : 𝔾 p) ^ k * a * ((g₀ : 𝔾 p) ^ k)⁻¹) * (g₀ : 𝔾 p)⁻¹ := by rw [pow_succ']; group
    rw [Function.iterate_succ_apply', ih.1, S'.levelConjugationHom_loc S' hg ih.2.1 ih.2.2, e, pow_succ', mul_smul]
    exact ⟨rfl, hS _ ih.2.1, hg _ ih.2.2⟩

theorem iterate_torMap {H : Type*} {f : H → H} {ι : Type*} (k : ℕ) (t : ι → H) (i : ι) :
    ((fun u : ι → H => f ∘ u))^[k] t i = f^[k] (t i) := by
  induction k generalizing t with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, Function.iterate_succ_apply]; rfl

theorem conj_iterate (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ')
    (hg : ∀ a ∈ F'.G, (g₀ : 𝔾 p) * a * (g₀ : 𝔾 p)⁻¹ ∈ F'.G) (t : (S.above l.le).Tor N) :
    (⇑(torMap N ((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg)))^[p ^ n] t = t := by
  funext i
  refine (iterate_torMap (f := ⇑((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg)) (p ^ n) t i).trans ?_
  obtain ⟨a, ha, e⟩ := (S.above l.le).exists_prod_loc (t i)
  rw [e]
  have key : ∀ (k : ℕ) (x y : (S.above l.le).H), (⇑((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg))^[k] (x * y) =
      (⇑((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg))^[k] x * (⇑((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg))^[k] y :=
    fun k x y => by
      induction k with
      | zero => rfl
      | succ k ih => simp only [Function.iterate_succ_apply', ih, map_mul]
  let φ : (S.above l.le).H →* (S.above l.le).H :=
    MonoidHom.mk' (fun x => (⇑((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg))^[p ^ n] x) (key _)
  show φ (∏ v, _) = _
  rw [map_prod]
  refine Finset.prod_congr rfl fun v _ => ?_
  show (⇑((S.above l.le).levelConjugationHom (S.above l.le) g₀ hg))^[p ^ n] _ = _
  rw [(conjH_iterate _ hg (fun w hw => (show (g₀ : 𝔾 p) • w ∈ S from (S.smul_mem_iff g₀.2).2 hw))
    ((Lev.mem_primes _).1 v.2) (ha v).2 _).1]
  exact Lev.loc_smul _ (pow_mem_layer hψ l g₀)

theorem loc_mem_of_cl (hψ : ψ ∈ S.homs ℤ_[p]) (l : IsLayer ψ n ψ') (V : OpenSubgroup (S.above l.le).H) (w : Place p)
    (hw : w ∈ S) (inv : ∀ g ∈ F.G, ∀ a ∈ F'.G, g • w = w →
      (S.above l.le).loc w (g * a * g⁻¹) / (S.above l.le).loc w a ∈ V)
    {E₀ : 𝔾 p} (hE : E₀ ∈ w.D ⊓ F'.G) (h1 : S.loc w E₀ = 1) : (S.above l.le).loc w E₀ ∈ V := by
  classical
  let S' := S.above l.le
  let D := w.D ⊓ F.G
  let L : Subgroup D := F'.G.subgroupOf D
  have hmem : ∀ {x : D}, x ∈ L → (x : 𝔾 p) ∈ w.D ⊓ F'.G := fun {x} hx => ⟨x.2.1, hx⟩
  let K : Subgroup D :=
    { carrier := {x | x ∈ L ∧ S'.loc w x ∈ V}
      one_mem' := ⟨one_mem _, by rw [OneMemClass.coe_one, loc_one]; exact V.one_mem⟩
      mul_mem' := fun {x y} hx hy => ⟨mul_mem hx.1 hy.1, by
        rw [Subgroup.coe_mul, S'.loc_mul (hmem hx.1) (hmem hy.1)]; exact V.mul_mem hx.2 hy.2⟩
      inv_mem' := fun {x} hx => ⟨inv_mem hx.1, by
        have := S'.loc_mul (hmem hx.1) (Subgroup.inv_mem _ (hmem hx.1))
        rw [mul_inv_cancel, loc_one] at this
        rw [Subgroup.coe_inv, eq_inv_of_mul_eq_one_right this.symm]
        exact V.inv_mem hx.2⟩ }
  have hG' : IsOpen (F'.G : Set (𝔾 p)) := F'.K.isOpen
  have hKo : IsOpen (K : Set D) := by
    have hLo : IsOpen (L : Set D) := hG'.preimage continuous_subtype_val
    have hc : Continuous fun x : L => S'.loc w ((x : D) : 𝔾 p) :=
      (map_continuous (S'.locHom w)).comp (f := fun x : L => (⟨((x : D) : 𝔾 p), hmem x.2⟩ : ↥(w.D ⊓ F'.G))) (by fun_prop)
    have := hLo.isOpenEmbedding_subtypeVal.isOpenMap _ (V.isOpen.preimage hc)
    convert this using 1
    ext x
    exact ⟨fun hx => ⟨⟨x, hx.1⟩, hx.2, rfl⟩, by rintro ⟨y, hy, rfl⟩; exact ⟨y.2, hy⟩⟩
  have step : ∀ a b : D, ψ ⟨b, b.2.2⟩ ∣ ψ ⟨a, a.2.2⟩ → a * b * a⁻¹ * b⁻¹ ∈ K := fun a b hd => by
    obtain ⟨k, hk⟩ := exists_pow_mul_mem hψ l hd
    let m : D := (b ^ k)⁻¹ * a
    have hm : m ∈ L := by
      show (m : 𝔾 p) ∈ F'.G
      convert hk using 1
    have hbm : b * m⁻¹ * b⁻¹ ∈ L := conj_mem_layer hψ l b.2.2 (inv_mem hm : (m⁻¹ : D) ∈ L)
    have h2 : m * (b * m⁻¹ * b⁻¹) ∈ K := by
      refine ⟨mul_mem hm hbm, ?_⟩
      rw [Subgroup.coe_mul, S'.loc_mul (hmem hm) (hmem hbm)]
      have e1 : S'.loc w (((m⁻¹ : D)) : 𝔾 p) = (S'.loc w (m : 𝔾 p))⁻¹ := by
        refine eq_inv_of_mul_eq_one_right ?_
        rw [← S'.loc_mul (hmem hm) (hmem (inv_mem hm)), ← Subgroup.coe_mul, mul_inv_cancel, OneMemClass.coe_one, loc_one]
      have := inv _ b.2.2 _ (hmem (inv_mem hm)).2 b.2.1
      rw [show (S.above l.le).loc w ((m⁻¹ : D) : 𝔾 p) = S'.loc w ((m⁻¹ : D) : 𝔾 p) from rfl, e1, div_inv_eq_mul] at this
      rw [mul_comm]
      exact this
    have h3 : a * b * a⁻¹ * b⁻¹ = b ^ k * (m * (b * m⁻¹ * b⁻¹)) * (b ^ k)⁻¹ := by simp only [m]; group
    rw [h3]
    refine ⟨conj_mem_layer hψ l (b ^ k).2.2 h2.1, ?_⟩
    have := inv _ (b ^ k).2.2 _ h2.1 (b ^ k).2.1
    have h4 := V.mul_mem this h2.2
    exact Eq.subst (motive := fun z => z ∈ V) (div_mul_cancel _ _) h4
  have hcomm : commutator D ≤ K := by
    rw [commutator_def, Subgroup.commutator_le]
    intro a _ b _
    rcases ValuationRing.dvd_total (ψ ⟨b, b.2.2⟩) (ψ ⟨a, a.2.2⟩) with hd | hd
    · exact step a b hd
    · have := K.inv_mem (step b a hd)
      convert this using 1
      rw [commutatorElement_def]; group
  obtain ⟨m, hm⟩ := exists_pow_mem V
  have hexp : ∀ x : D, x ^ p ^ (n + m) ∈ K := fun x => by
    have hx : x ^ p ^ n ∈ L := by
      show ((x ^ p ^ n : D) : 𝔾 p) ∈ F'.G
      simpa using pow_mem_layer hψ l ⟨x, x.2.2⟩
    rw [pow_add, pow_mul]
    exact ⟨pow_mem hx _, by rw [SubmonoidClass.coe_pow, loc_pow _ (hmem hx)]; exact hm _⟩
  have hle : clKer D Set.univ ≤ K := sInf_le ⟨hKo, hcomm, ⟨n + m, hexp⟩, fun v hv => (hv trivial).elim⟩
  rw [S.loc_eq_one_iff hw] at h1
  have hD : E₀ ∈ D := ⟨hE.1, l.le hE.2⟩
  rw [cl, dif_pos hD] at h1
  exact (hle ((QuotientGroup.eq_one_iff _).1 h1)).2
where
  exists_pow_mem {G : Type} [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (V : OpenSubgroup G) :
      ∃ m, ∀ g : G, g ^ p ^ m ∈ V := by
    have := IsFiniteZpModule.isTopologicalGroup (p := p) (G := G)
    have := IsFiniteZpModule.compactSpace (p := p) (G := G)
    have : Finite (G ⧸ V.toSubgroup) := V.toSubgroup.quotient_finite_of_isOpen V.isOpen
    have hp : IsPGroup p (G ⧸ V.toSubgroup) := fun q => by
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨k, hk⟩ := IsFiniteZpModule.pow_mem V g
      exact ⟨k, by rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]; exact hk⟩
    obtain ⟨m, hm⟩ := hp.exists_card_eq
    refine ⟨m, fun g => (QuotientGroup.eq_one_iff (N := V.toSubgroup) _).1 ?_⟩
    rw [QuotientGroup.mk_pow, ← hm, pow_card_eq_one']

end ArtinAllFieldsProofs.TorusHomComponents
