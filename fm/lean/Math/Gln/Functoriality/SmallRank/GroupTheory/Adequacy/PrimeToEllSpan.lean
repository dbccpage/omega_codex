import Gln.Functoriality.SmallRank.GaloisRepresentations.Adequacy.CocyclesModuloScalars
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage

namespace AutomorphyLifting.AdequateSpanPrimeToEll
variable {m l : ℕ} [Fact l.Prime]

noncomputable def PrimeToEllOrderSpan (H : Subgroup (GL (Fin m) (kl l))) : Submodule (kl l) (Mat m (kl l)) :=
  Submodule.span (kl l) {x | ∃ g ∈ (H : Set (GL (Fin m) (kl l))), g.val = x ∧ ¬ l ∣ orderOf g}

theorem pow_mem_primeToEllSpan {H : Subgroup (GL (Fin m) (kl l))} {σ : GL (Fin m) (kl l)} (hσ : σ ∈ H)
    (ho : ¬ l ∣ orderOf σ) (i : ℕ) : (σ ^ i).val ∈ PrimeToEllOrderSpan H :=
  Submodule.subset_span ⟨σ ^ i, H.pow_mem hσ i, rfl, fun d => ho (d.trans
    (orderOf_dvd_of_pow_eq_one (by rw [← pow_mul, mul_comm, pow_mul, pow_orderOf_eq_one, one_pow])))⟩

theorem proj_mem {H : Subgroup (GL (Fin m) (kl l))} {σ : GL (Fin m) (kl l)} (hσ : σ ∈ H)
    (ho : ¬ l ∣ orderOf σ) {α : kl l} {e : Mat m (kl l)} (h1 : σ.val * e = α • e)
    (h2 : e * σ.val = α • e) (h3 : ∀ v, σ.val *ᵥ v = α • v → e *ᵥ v = v) (he : e ≠ 0) :
    e ∈ PrimeToEllOrderSpan H := by
  set n := orderOf σ with hn
  have n0 : n ≠ 0 := fun z => ho (z ▸ dvd_zero _)
  have nk : (n : kl l) ≠ 0 := fun z => ho ((CharP.cast_eq_zero_iff _ l _).1 z)
  have pw : ∀ i : ℕ, e * (σ ^ i).val = α ^ i • e := fun i => by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [pow_succ, Units.val_mul, ← mul_assoc, ih, smul_mul_assoc, h2, smul_smul, pow_succ]
  have αn : α ^ n = 1 := by
    have := pw n
    rw [hn, pow_orderOf_eq_one, Units.val_one, mul_one, ← hn] at this
    have z : (α ^ n - 1) • e = 0 := by rw [sub_smul, ← this, one_smul, sub_self]
    exact sub_eq_zero.1 ((smul_eq_zero.1 z).resolve_right he)
  have α0 : α ≠ 0 := fun z => by
    rw [z, zero_pow n0] at αn; exact zero_ne_one αn
  let f : ℕ → Mat m (kl l) := fun i => α⁻¹ ^ i • (σ ^ i).val
  let P : Mat m (kl l) := ∑ i ∈ Finset.range n, f i
  have fn : f n = f 0 := by
    show α⁻¹ ^ n • (σ ^ n).val = α⁻¹ ^ 0 • (σ ^ 0).val
    rw [show σ ^ n = 1 from pow_orderOf_eq_one σ, inv_pow, αn, inv_one, pow_zero, pow_zero]
  have sh : ∑ i ∈ Finset.range n, f (i + 1) = P := by
    have a := Finset.sum_range_succ f n
    have b := Finset.sum_range_succ' f n
    rw [a, fn] at b
    exact (add_right_cancel b).symm
  have hP : σ.val * P = α • P := by
    conv_rhs => rw [← sh]
    rw [Finset.mul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    show σ.val * (α⁻¹ ^ i • (σ ^ i).val) = α • (α⁻¹ ^ (i + 1) • (σ ^ (i + 1)).val)
    rw [mul_smul_comm, smul_smul, pow_succ' σ, Units.val_mul, pow_succ' α⁻¹, ← mul_assoc,
      mul_inv_cancel₀ α0, one_mul]
  have eP : e * P = (n : kl l) • e := by
    simp only [P, Finset.mul_sum, f, mul_smul_comm, pw, smul_smul, inv_pow]
    rw [Finset.sum_congr rfl fun i _ => by
      rw [inv_mul_cancel₀ (pow_ne_zero i α0), one_smul]]
    simp [Nat.cast_smul_eq_nsmul]
  have eP2 : e * P = P := by
    refine Matrix.toLin'.injective (LinearMap.ext fun v => ?_)
    simp only [Matrix.toLin'_apply, ← Matrix.mulVec_mulVec]
    refine h3 _ ?_
    rw [Matrix.mulVec_mulVec, hP, Matrix.smul_mulVec]
  have : e = (n : kl l)⁻¹ • P := by
    rw [← eP2, eP, smul_smul, inv_mul_cancel₀ nk, one_smul]
  rw [this]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ ?_)
  exact pow_mem_primeToEllSpan hσ ho i

theorem conj_mem_primeToEllSpan {H : Subgroup (GL (Fin m) (kl l))} {g : GL (Fin m) (kl l)} (hg : g ∈ H)
    {s : Mat m (kl l)} (hs : s ∈ PrimeToEllOrderSpan H) : g⁻¹.val * s * g.val ∈ PrimeToEllOrderSpan H := by
  induction hs using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨h, hh, rfl, ho⟩ := hx
    refine Submodule.subset_span ⟨g⁻¹ * h * g, ?_, rfl, ?_⟩
    · exact H.mul_mem (H.mul_mem (H.inv_mem hg) hh) hg
    · have : orderOf (g⁻¹ * h * g) = orderOf h := by
        have := orderOf_injective (MulAut.conj g⁻¹).toMonoidHom (MulEquiv.injective _) h
        simpa using this
      rwa [this]
  | zero => simp
  | add x y _ _ a b => rw [mul_add, add_mul]; exact Submodule.add_mem _ a b
  | smul a x _ b =>
    rw [mul_smul_comm, smul_mul_assoc]; exact Submodule.smul_mem _ _ b

noncomputable def TracePairingOrthogonal (H : Subgroup (GL (Fin m) (kl l))) : Submodule (kl l) (Mat m (kl l)) where
  carrier := {y | ∀ s ∈ PrimeToEllOrderSpan H, (s * y).trace = 0}
  zero_mem' := fun s _ => by simp
  add_mem' := fun {a b} ha hb s hs => by rw [mul_add, trace_add, ha s hs, hb s hs, add_zero]
  smul_mem' := fun a y hy s hs => by rw [mul_smul_comm, trace_smul, hy s hs, smul_zero]

theorem Wp_ne {H : Subgroup (GL (Fin m) (kl l))} (h : PrimeToEllOrderSpan H ≠ ⊤) : TracePairingOrthogonal H ≠ ⊥ := by
  classical
  obtain ⟨f, f0, hf⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 h)
  let y : Mat m (kl l) := of fun i j => f (single j i 1)
  have tr : ∀ s : Mat m (kl l), (s * y).trace = f s := fun s => by
    conv_rhs => rw [matrix_eq_sum_single s]
    simp only [trace, diag, mul_apply, y, of_apply, map_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show single i j (s i j) = s i j • single i j (1 : kl l) by
      rw [Matrix.smul_single, smul_eq_mul, mul_one], map_smul, smul_eq_mul]
  intro e
  have y0 : y ∈ TracePairingOrthogonal H := fun s hs => by rw [tr]; exact hf hs
  rw [e, Submodule.mem_bot] at y0
  exact f0 (LinearMap.ext fun s => by rw [← tr, y0]; simp)

theorem Wp_stable {H : Subgroup (GL (Fin m) (kl l))} {g : GL (Fin m) (kl l)} (hg : g ∈ H)
    {x : Mat m (kl l)} (hx : x ∈ TracePairingOrthogonal H) : g.val * x * g⁻¹.val ∈ TracePairingOrthogonal H := fun s hs => by
  have := hx _ (conj_mem_primeToEllSpan hg hs)
  rw [← this, ← mul_assoc, ← mul_assoc, trace_mul_comm, ← mul_assoc, ← mul_assoc]

theorem span_of_adequate (H : Subgroup (GL (Fin m) (kl l)))
    (h : Adequate (H : Set (GL (Fin m) (kl l)))) : PrimeToEllOrderSpan H = ⊤ := by
  by_contra hne
  let Q : Set (Submodule (kl l) (Mat m (kl l))) := {V | V ≠ ⊥ ∧ V ≤ TracePairingOrthogonal H ∧
    ∀ g ∈ (H : Set (GL (Fin m) (kl l))), ∀ x ∈ V, g.val * x * g⁻¹.val ∈ V}
  have hQ : Q.Nonempty := ⟨TracePairingOrthogonal H, Wp_ne hne, le_rfl, fun g hg x hx => Wp_stable hg hx⟩
  obtain ⟨V, ⟨v0, vW, vs⟩, hmin⟩ := (wellFounded_lt (α := Submodule (kl l) (Mat m (kl l)))).has_min Q hQ
  obtain ⟨σ, hσ, ho, α, e, -, h1, h2, h3, x, hx, tr⟩ := h.2.2 V v0 vs fun V' le st => by
    by_cases b : V' = ⊥
    · exact Or.inl b
    · refine Or.inr (le_antisymm le ?_)
      by_contra n
      exact hmin V' ⟨b, le.trans vW, st⟩ (lt_of_le_not_ge le n)
  have e0 : e ≠ 0 := fun z => tr (by simp [z])
  exact tr (vW hx e (proj_mem hσ ho h1 h2 h3 e0))

end AutomorphyLifting.AdequateSpanPrimeToEll
end
section

open CharactersWithLocalConditions AutomorphyLiftingStatement Matrix ResidualImage TameTaylorWilesSystems TameTaylorWilesSystems.Ad
open scoped Kronecker

namespace AutomorphyLifting.AdequateSpanPrimeToEll
section sw
variable {k : Type} [Field k] {m c : ℕ}

noncomputable def eS (m c : ℕ) : Fin (m * c) ≃ Fin (c * m) :=
  finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv)

noncomputable def sA (k : Type) [Field k] (m c : ℕ) : Mat (m * c) k ≃ₐ[k] Mat (c * m) k :=
  Matrix.reindexAlgEquiv k k (eS m c)

theorem sA_kronecker_swap (A : Mat m k) (B : Mat c k) : sA k m c (kM2 A B) = kM2 B A := by
  ext p q
  simp [sA, eS, kM2, reindexAlgEquiv_apply, mul_comm]

noncomputable def kap (k : Type) [Field k] (m c : ℕ) : GL (Fin c) k × GL (Fin m) k →* GL (Fin (m * c)) k :=
  kroneckerProdHom.comp (MulEquiv.prodComm (M := GL (Fin c) k) (N := GL (Fin m) k)).toMonoidHom

theorem kap_val (x : GL (Fin c) k × GL (Fin m) k) : (kap k m c x).val = kM2 x.2.val x.1.val := rfl

theorem sA_v (x : GL (Fin c) k × GL (Fin m) k) : sA k m c (kap k m c x).val = (kroneckerProdHom x).val := by
  rw [kap_val, sA_kronecker_swap, kroneckerProdHom_val]

theorem sA_kap_inv_eq_kroneckerProdHom_inv (x : GL (Fin c) k × GL (Fin m) k) : sA k m c (kap k m c x)⁻¹.val = (kroneckerProdHom x)⁻¹.val := by
  rw [← map_inv, ← map_inv, sA_v]

theorem span_kronecker_eq_top_of_fibres (T : Set (Mat m k × Mat c k)) (S : Set (Mat m k)) (hS : Submodule.span k S = ⊤)
    (hT : ∀ h ∈ S, Submodule.span k {y | (h, y) ∈ T} = ⊤) :
    Submodule.span k ((fun x => kM2 x.1 x.2) '' T) = ⊤ := by
  set V := Submodule.span k ((fun x : Mat m k × Mat c k => kM2 x.1 x.2) '' T)
  have h1 : ∀ h ∈ S, ∀ y, kM2 h y ∈ V := fun h hh y => by
    have hy : y ∈ Submodule.span k {y | (h, y) ∈ T} := by rw [hT h hh]; trivial
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨_, hy, rfl⟩
    | zero => simp [kM2]
    | add x y _ _ a b => rw [kM2, kronecker_add]; exact V.add_mem a b
    | smul a x _ b => rw [kM2, kronecker_smul]; exact V.smul_mem a b
  have h2 : ∀ u x, kM2 x u ∈ V := fun u x => by
    have hx : x ∈ Submodule.span k S := by rw [hS]; trivial
    induction hx using Submodule.span_induction with
    | mem x hx => exact h1 x hx u
    | zero => simp [kM2]
    | add x y _ _ a b => rw [kM2, add_kronecker]; exact V.add_mem a b
    | smul a x _ b => rw [kM2, smul_kronecker]; exact V.smul_mem a b
  rw [eq_top_iff]
  intro Y _
  have : Y = ∑ i, ∑ j, kM2 (kroneckerBlock i j Y) (single i j 1) := kroneckerBlock_ext fun i j => by
    ext a b
    simp [kroneckerBlock, kM2, Matrix.sum_apply, single_apply, ite_and]
  rw [this]
  exact V.sum_mem fun i _ => V.sum_mem fun j _ => h2 _ _

theorem span_left {n : ℕ} (B : GL (Fin n) k) (N : Set (GL (Fin n) k))
    (h : Submodule.span k ((fun g : GL (Fin n) k => g.val) '' N) = ⊤) :
    Submodule.span k ((fun g : GL (Fin n) k => B.val * g.val) '' N) = ⊤ := by
  rw [eq_top_iff]
  intro Y _
  have hy : B⁻¹.val * Y ∈ Submodule.span k ((fun g : GL (Fin n) k => g.val) '' N) := by
    rw [h]; trivial
  have key : ∀ Z ∈ Submodule.span k ((fun g : GL (Fin n) k => g.val) '' N),
      B.val * Z ∈ Submodule.span k ((fun g : GL (Fin n) k => B.val * g.val) '' N) := fun Z hZ => by
    induction hZ using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨g, hg, rfl⟩ := hx
      exact Submodule.subset_span ⟨g, hg, rfl⟩
    | zero => simp
    | add x y _ _ a b => rw [mul_add]; exact Submodule.add_mem _ a b
    | smul a x _ b => rw [mul_smul_comm]; exact Submodule.smul_mem _ _ b
  have := key _ hy
  rwa [← mul_assoc, Units.mul_inv, one_mul] at this
end sw

variable {m c l : ℕ} [Fact l.Prime]

theorem main (hm : 0 < m) (hc : 0 < c) (H₀ N : Subgroup G) (r : Rep m (kl l)) (u : Rep c (kl l))
    (hr : IsHom H₀ r) (hu : IsHom H₀ u) (hf : (r '' H₀).Finite) (had : Adequate (r '' H₀))
    (hN : N ≤ H₀) (h1 : ∀ g ∈ N, r g = 1) (hI : Irr N u) (Uc : Subgroup (GL (Fin c) (kl l)))
    (fU : Finite Uc) (oU : ¬ l ∣ Nat.card Uc) (hUc : ∀ g ∈ H₀, u g ∈ Uc) :
    IsAdequateSpanning (kroneckerRep₃ r u '' H₀) := by
  have hl : l.Prime := Fact.out
  let Rg := imS H₀ r hr
  have had' : Adequate (Rg : Set (GL (Fin m) (kl l))) := had
  have fR : Finite Rg := hf.to_subtype
  let Γ := imS H₀ _ (hu.prod' hr)
  let Nn : Subgroup (GL (Fin c) (kl l)) := Γ.comap (MonoidHom.inl _ _)
  have g1 : ∀ x ∈ Γ, x.1 ∈ Uc := by
    rintro _ ⟨a, ha, rfl⟩; exact hUc a ha
  have g2 : ∀ x ∈ Γ, x.2 ∈ Rg := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨a, ha, rfl⟩
  have gU : ∀ w ∈ Rg, ∃ x ∈ Γ, x.2 = w := by
    rintro _ ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  have hNn : ∀ n ∈ Nn, ((n, 1) : _) ∈ Γ := fun n hn => hn
  have nUc : Nn ≤ Uc := fun n hn => g1 _ (hNn n hn)
  have fN : Finite Nn := Finite.of_injective _ (Subgroup.inclusion_injective nUc)
  have ind : ¬ l ∣ Nn.relIndex Uc := fun d => oU (d.trans (Nn.subgroupOf Uc).index_dvd_card)
  have ix : ¬ l ∣ (⊥ : Subgroup _).relIndex Nn := by
    rw [Subgroup.relIndex_bot_left]
    exact fun d => oU (d.trans (Subgroup.card_dvd_of_le nUc))
  have ad1 : ∀ f : GL (Fin c) (kl l) → kl l, (∀ g ∈ Nn, ∀ h ∈ Nn, f (g * h) = f g + f h) →
      ∀ g ∈ Nn, f g = 0 := fun f hf' => hom_res ix hf' fun g hg => by
    have := hf' 1 Nn.one_mem 1 Nn.one_mem
    rw [Subgroup.mem_bot.1 hg]; simpa using this
  have ad2 : ∀ f : GL (Fin c) (kl l) → Mat c (kl l),
      (∀ g ∈ Nn, ∀ h ∈ Nn, ∃ a : kl l, f (g * h) = f g + g.val * f h * g⁻¹.val + a • 1) →
      ∃ X, ∀ g ∈ Nn, ∃ a : kl l, f g = g.val * X * g⁻¹.val - X + a • 1 := fun f hf' =>
    cob_res (ψ := MonoidHom.id _) ix hf' (cob_bot hf')
  have spN : Submodule.span (kl l) ((fun g : GL (Fin c) (kl l) => g.val) '' Nn) = ⊤ := by
    refine eq_top_mono (Submodule.span_mono ?_) (burnside hc (hu.mono hN) hI)
    rintro _ ⟨g, hg, rfl⟩
    exact ⟨u g, ⟨g, hN hg, Prod.ext rfl (h1 g hg)⟩, rfl⟩
  have fΓ : Finite Γ := Finite.of_injective
    (fun x : Γ => ((⟨x.1.1, g1 _ x.2⟩ : Uc), (⟨x.1.2, g2 _ x.2⟩ : Rg))) fun x y e =>
      Subtype.ext (Prod.ext (congrArg (·.1.1) e) (congrArg (·.2.1) e))
  let T := Γ.map (kap (kl l) m c)
  have hT : (T : Set _) = kroneckerRep₃ r u '' H₀ := by
    rw [Subgroup.coe_map]; exact Set.image_image _ (fun g => (u g, r g)) _
  have fT : Finite T := Finite.of_surjective _ (MonoidHom.subgroupMap_surjective _ _)
  have mT : ∀ x ∈ Γ, kap (kl l) m c x ∈ T := fun x hx => ⟨x, hx, rfl⟩
  rw [← hT]
  refine as_of T (fun f hf' g hg => ?_) (fun f hf' => ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := hg
    exact core_h1 Γ Nn Uc Rg g1 g2 gU hNn ind ad1 had'.1 (f ∘ kap (kl l) m c) (fun a ha b hb => by
      simp only [Function.comp, map_mul]; exact hf' _ (mT a ha) _ (mT b hb)) x hx
  · obtain ⟨X, hX⟩ := core_h2 Γ Nn Uc Rg g1 g2 gU hNn ind ad1 hc hm ad2 spN had'.2.1
      (fun x => sA (kl l) m c (f (kap (kl l) m c x))) fun x hx y hy => by
        obtain ⟨a, ha⟩ := hf' _ (mT x hx) _ (mT y hy)
        have ha' : f (kap (kl l) m c x * kap (kl l) m c y) = f (kap (kl l) m c x) +
            (kap (kl l) m c x).val * f (kap (kl l) m c y) * (kap (kl l) m c x)⁻¹.val + a • 1 := ha
        refine ⟨a, ?_⟩
        beta_reduce
        rw [map_mul (kap (kl l) m c), ha']
        simp only [map_add, map_mul, map_smul, map_one, sA_v, sA_kap_inv_eq_kroneckerProdHom_inv]
    refine ⟨(sA (kl l) m c).symm X, fun g hg => ?_⟩
    obtain ⟨x, hx, rfl⟩ := hg
    obtain ⟨a, ha⟩ := hX x hx
    refine ⟨a, (sA (kl l) m c).injective ?_⟩
    have ha' : sA (kl l) m c (f (kap (kl l) m c x)) = _ := ha
    rw [ha']
    simp only [MonoidHom.id_apply, map_add, map_sub, map_mul, map_smul, map_one, sA_v, sA_kap_inv_eq_kroneckerProdHom_inv,
      AlgEquiv.apply_symm_apply]
  · have hs := span_kronecker_eq_top_of_fibres
      {y : Mat m (kl l) × Mat c (kl l) | ∃ x ∈ Γ, (x.2.val, x.1.val) = y ∧ ¬ l ∣ orderOf x.1 ∧
        ¬ l ∣ orderOf x.2} _ (span_of_adequate Rg had') ?_
    · refine eq_top_mono (Submodule.span_mono ?_) hs
      rintro _ ⟨_, ⟨x, hx, rfl, o1, o2⟩, rfl⟩
      refine ⟨kap (kl l) m c x, mT x hx, rfl, fun d => ?_⟩
      have : orderOf (kap (kl l) m c x) ∣ orderOf x.1 * orderOf x.2 := orderOf_dvd_of_pow_eq_one (by
        rw [← map_pow]
        convert map_one (kap (kl l) m c)
        exact Prod.ext (by simp [pow_mul, pow_orderOf_eq_one])
          (by simp [pow_mul', pow_orderOf_eq_one]))
      exact (hl.dvd_mul.1 (d.trans this)).elim o1 o2
    · rintro _ ⟨g, ⟨a, ha, rfl⟩, rfl, og⟩
      refine eq_top_mono (Submodule.span_mono ?_) (span_left (u a) (Nn : Set _) spN)
      rintro _ ⟨n, hn, rfl⟩
      have mem : ((u a, r a) * (n, 1) : _) ∈ Γ := Γ.mul_mem ⟨a, ha, rfl⟩ (hNn n hn)
      refine ⟨_, mem, by simp, fun d => oU (d.trans (Subgroup.orderOf_dvd_natCard Uc (g1 _ mem))), ?_⟩
      simpa using og

end AutomorphyLifting.AdequateSpanPrimeToEll
end
