import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.WittRigidity.Perfectness
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Adele
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.GoodReduction
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.FormalGroup
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.IntegralModel.LocalParameters
noncomputable section
open Matrix NumberField Filter Topology
open scoped ComplexOrder
namespace ArtinSoluble.Z.K.WittRigidity
open Good
variable (k : Type) [Field k] [NumberField k] {p : ℕ} [hp : Fact p.Prime] (X : CMTypeData k p) (n : Type) [Fintype n]

def Lat : Submodule (𝓞 k) (n → k) := LinearMap.range ((Algebra.linearMap (𝓞 k) k).compLeft n)

def Tor : Type := (n → k) ⧸ Lat k n
deriving AddCommGroup, Module (𝓞 k)

variable {k}
local notation "𝐋" => stdLat (CMTypeData.Φ X) n

theorem hyp : Hyp 𝐋 X.ι := X.goodHyp X.isLevel_std.tors

def Off (S : Set (Pl k)) : Submodule (𝓞 k) (Tor k n) where
  carrier := {q | ∀ w ∈ S, ∃ a ∉ w.asIdeal, a • q = 0}
  zero_mem' w _ := ⟨1, w.asIdeal.primeCompl.one_mem, smul_zero _⟩
  add_mem' {q r} h h' w hw := let ⟨a, ha, e⟩ := h w hw; let ⟨b, hb, e'⟩ := h' w hw
    ⟨a * b, w.asIdeal.primeCompl.mul_mem ha hb, by rw [mul_smul, smul_add, e', add_zero, smul_comm, e, smul_zero]⟩
  smul_mem' c q h w hw := (h w hw).imp fun a h => ⟨h.1, by rw [smul_comm, h.2, smul_zero]⟩

def Ker (a : 𝓞 k) : Submodule (𝓞 k) (Tor k n) := Off n X.connᶜ ⊓ Submodule.torsionBy _ _ a

def IsMul (a : 𝓞 k) : Prop := ∀ σ ∉ X.Φ, ‖X.ι (σ a)‖ = 1

variable {n}

def cl : (n → k) →ₗ[𝓞 k] Tor k n := (Lat k n).mkQ
def rep (q : Tor k n) : n → k := Quotient.out q
@[simp] theorem cl_rep (q : Tor k n) : cl (rep q) = q := Quotient.out_eq q
theorem cl_eq_zero {y : n → k} : cl y = 0 ↔ ∃ a : n → 𝓞 k, (fun i => (a i : k)) = y := Submodule.Quotient.mk_eq_zero _
attribute [irreducible] cl rep

def pt (q : Tor k n) : n × X.Φ → ℂ := emb X.Φ (rep q)

def Rep (z : n × X.Φ → ℂ) (q : Tor k n) : Prop := ∃ y, emb X.Φ y = z ∧ cl y = q

theorem rep_pt (q : Tor k n) : Rep X (pt X q) q := ⟨_, rfl, cl_rep q⟩

variable {X} {H : Matrix (n × X.Φ) (n × X.Φ) ℂ} {f g : (n × X.Φ → ℂ) → ℂ} {q r : Tor k n} {a : 𝓞 k} {z z' : n × X.Φ → ℂ} {y : n → k}

def rat (f g : (n × X.Φ → ℂ) → ℂ) (q : Tor k n) : ℂ := f (pt X q) / g (pt X q)

def IsUnitAtTorsionPoint (g : (n × X.Φ → ℂ) → ℂ) (q : Tor k n) : Prop := ‖X.ι (g (pt X q))‖ = 1

theorem emb_mem : emb X.Φ y ∈ 𝐋 ↔ cl y = 0 := by
  rw [cl_eq_zero]; exact exists_congr fun _ => X.emb_injective.eq_iff

theorem isConn_iff : X.IsConn 𝐋 y ↔ cl y ∈ Off n X.connᶜ :=
  forall₂_congr fun _ _ => exists_congr fun a => and_congr_right' (by rw [← map_smul]; exact emb_mem)

theorem Rep.tor (h : Rep X z q) : z ∈ tor 𝐋 := X.isLevel_std.tors.ge (h.imp fun _ h => h.1)

theorem exists_rep (h : z ∈ tor 𝐋) : ∃ q, Rep X z q := let ⟨y, h⟩ := X.isLevel_std.tors.le h; ⟨_, y, h, rfl⟩

theorem Rep.add : Rep X z q → Rep X z' r → Rep X (z + z') (q + r) := by
  rintro ⟨y, rfl, rfl⟩ ⟨y', rfl, rfl⟩; exact ⟨y + y', map_add _ _ _, map_add _ _ _⟩

theorem Rep.nsmul (h : Rep X z q) (m : ℕ) : Rep X (m • z) (m • q) := by
  obtain ⟨y, rfl, rfl⟩ := h; exact ⟨m • y, map_nsmul _ _ _, map_nsmul _ _ _⟩

theorem Rep.unique : Rep X z q → Rep X z r → q = r := by
  rintro ⟨y, rfl, rfl⟩ ⟨y', h, rfl⟩; rw [X.emb_injective h]

theorem rep_zero : Rep X z 0 ↔ z ∈ 𝐋 := ⟨fun ⟨_, a, b⟩ => a ▸ emb_mem.2 b, fun h => by
  obtain ⟨_, y, rfl, rfl⟩ := exists_rep (le_tor h); exact ⟨y, rfl, emb_mem.1 h⟩⟩

theorem Rep.iff (h : Rep X z q) : Rep X z' q ↔ z' - z ∈ 𝐋 := by
  refine ⟨?_, fun k => by simpa using h.add (rep_zero.2 k)⟩
  obtain ⟨y, rfl, rfl⟩ := h
  rintro ⟨y', rfl, e⟩; rw [← map_sub, emb_mem, map_sub, e, sub_self]

theorem Rep.ratio (h : Rep X z q) (o : IsPol 𝐋 H) (hf : f ∈ N 𝐋 H) (hg : g ∈ N 𝐋 H) : f z / g z = rat f g q :=
  N_ratio o hf hg ((rep_pt X q).iff.1 h)

theorem Rep.norm (h : Rep X z q) (o : IsPol 𝐋 H) (hf : f ∈ N 𝐋 H) : ‖X.ι (f z)‖ = ‖X.ι (f (pt X q))‖ :=
  N_norm o hf (rep_pt X q).tor ((rep_pt X q).iff.1 h)

theorem off_map {S} (τ : Tor k n →ₗ[𝓞 k] Tor k n) (h : q ∈ Off n S) : τ q ∈ Off n S := fun w hw =>
  (h w hw).imp fun a h => ⟨h.1, by rw [← map_smul, h.2, map_zero]⟩

theorem off_eq_zero {S} (h : q ∈ Off n S) (h' : q ∈ Off n Sᶜ) : q = 0 := by
  by_contra ne
  obtain ⟨P, hP, le⟩ := (Ideal.torsionOf (𝓞 k) _ q).exists_le_maximal (by simpa)
  let w : Pl k := ⟨P, hP.isPrime, Ring.ne_bot_of_isMaximal_of_not_isField hP (RingOfIntegers.not_isField k)⟩
  obtain ⟨a, ha, e⟩ := (em (w ∈ S)).elim (h w) (h' w)
  exact ha (le e)

theorem normalizedValue_mem_NI {L θ} (h : IsInt X.ι L H θ) : normalisedValue H θ ∈ IntegralNormalisedThetaSet L H X.ι := ⟨⟨θ, h.1, rfl⟩, h.2⟩

variable (H) in
structure Bas where
  r : ℕ
  x : Fin r → n × X.Φ → ℂ
  b : Fin r → (n × X.Φ → ℂ) → ℂ
  two : ∀ i, x i ∈ two 𝐋
  mem : ∀ i, b i ∈ IntegralNormalisedThetaSet 𝐋 H X.ι
  dual : ∀ i j, b i (x j) = if i = j then 1 else 0
  eq : ∀ f ∈ N 𝐋 H, ∀ z, f z = ∑ i, f (x i) * b i z

theorem nonempty_bas (h : IsPol 𝐋 H) : Nonempty (Bas H) :=
  let ⟨r, x, b, m, d, e⟩ := (hyp X n).exists_basis h le_rfl; ⟨r, x, b, fun i => (m i).1, fun i => (m i).2, d, e⟩

theorem Bas.fix (B : Bas H) {σ : RingAut ℂ} (h : ∀ f ∈ N 𝐋 H, ∃ f' ∈ N 𝐋 H, ∀ x ∈ Good.two 𝐋, f' x = σ (f x)) (i) :
    ∀ x ∈ Good.two 𝐋, σ (B.b i x) = B.b i x := fun x hx => by
  obtain ⟨f, hf, e⟩ := h _ (B.mem i).1
  rw [← e x hx, B.eq f hf]; simp [e _ (B.two _), B.dual]

theorem IsMul.ne (h : IsMul X a) : a ≠ 0 := by
  rintro rfl
  have h (σ) : σ ∈ X.Φ := by_contra fun n => by simpa using h σ n
  exact (X.type (Classical.arbitrary _)).1 (h _) (h _)

theorem card_ker (h : a ≠ 0) : Nat.card (Ker X n a) ∣ (Algebra.norm ℤ a).natAbs ^ Fintype.card n := by
  have h : (a : k) ≠ 0 := by simpa
  let φ : (n → 𝓞 k) →+ Tor k n := .mk' (fun y => cl fun i => (a : k)⁻¹ * y i) fun x y => by
    rw [← map_add]; congr 1; ext; simp [mul_add]
  refine (AddSubgroup.card_dvd_of_le (H := (Ker X n a).toAddSubgroup) (K := φ.range) fun q hq => ?_).trans ?_
  · obtain ⟨y, e⟩ := (cl_eq_zero (y := a • rep q)).1 (by rw [map_smul, cl_rep]; exact hq.2)
    exact ⟨y, (congrArg cl (funext fun i => (inv_mul_eq_iff_eq_mul₀ h).2 (congrFun e i))).trans (cl_rep q)⟩
  rw [← AddSubgroup.index_ker]
  refine (AddSubgroup.index_dvd_of_le (H := .pi .univ fun _ => (Ideal.span {a}).toAddSubgroup) fun y hy => ?_).trans ?_
  · choose c hc using fun i => Ideal.mem_span_singleton.1 (hy i trivial)
    exact cl_eq_zero.2 ⟨c, funext fun i => (eq_inv_mul_iff_mul_eq₀ h).2 (by rw [hc]; rfl)⟩
  rw [AddSubgroup.index_pi, Finset.prod_const, ← Ideal.absNorm_span_singleton]; rfl

variable (n) in
theorem IsMul.finite (h : IsMul X a) : Finite (Ker X n a) :=
  Nat.finite_of_card_ne_zero (ne_zero_of_dvd_ne_zero (pow_ne_zero _ (by simpa using h.ne)) (card_ker h.ne))

theorem trace (ha : IsMul X a) [Fintype (Ker X n a)] (o : IsPol 𝐋 H) (hf : f ∈ IntegralNormalisedThetaSet 𝐋 H X.ι) (hg : g ∈ IntegralNormalisedThetaSet 𝐋 H X.ι) (u : IsUnitAtTorsionPoint g q) :
    ‖X.ι ((∑ t : Ker X n a, rat f g (q + t)) / Fintype.card (Ker X n a))‖ ≤ 1 := by
  classical
  obtain ⟨θ₁, h1, rfl⟩ := hf.1
  obtain ⟨θ, h0, rfl⟩ := hg.1
  have := X.norm_trace_le (G := nv H θ₁ / nv H θ) ⟨H, θ, o, h0, hg.2⟩ ⟨1, θ₁, by rw [one_smul]; exact ⟨h1, hf.2⟩, by simp [normalizedValue_div]⟩
    ha.ne (x := rep q) ⟨(rep_pt X q).tor, u⟩ (Finset.univ.image fun t : Ker X n a => rep t.1)
    (Finset.forall_mem_image.2 fun t _ => ⟨isConn_iff.2 (by rw [cl_rep]; exact t.2.1),
      (emb_mem (y := a • rep t.1)).2 (by rw [map_smul, cl_rep]; exact t.2.2)⟩)
    fun y c e => ⟨rep (cl y), ⟨Finset.mem_image.2 ⟨⟨_, isConn_iff.1 c, (map_smul cl a y).symm.trans (emb_mem.1 e)⟩, Finset.mem_univ _, rfl⟩,
      emb_mem.2 (by simp)⟩, fun y' ⟨m, e⟩ => by
        obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 m
        rw [emb_mem, map_sub, sub_eq_zero] at e; rw [e, cl_rep]⟩
  rw [Finset.sum_image fun s _ t _ h => by simpa using congrArg cl h] at this
  simp only [map_add, Pi.div_apply, ((rep_pt X q).add (rep_pt X _)).ratio o hf.1 hg.1, ← pt.eq_1] at this
  rw [map_div₀, norm_div]
  refine div_le_one_of_le₀ (this.trans ?_) (norm_nonneg _)
  have e : ∏ σ : X.Φ, ‖X.ι (σ.1 a)‖ = ‖((Algebra.norm ℤ a).natAbs : ℂ_[p])‖ := by
    rw [Finset.prod_coe_sort X.Φ fun σ => ‖X.ι (σ a)‖, Finset.prod_subset X.Φ.subset_univ fun σ _ => ha σ, ← norm_prod, ← map_prod,
      Fintype.prod_equiv (RingHom.equivRatAlgHom k ℂ) _ (fun σ : k →ₐ[ℚ] ℂ => σ a) fun _ => by rfl, ← Algebra.norm_eq_prod_embeddings,
      ← Algebra.coe_norm_int, norm_natAbs]
    simp
  obtain ⟨c, hc⟩ := card_ker (X := X) (n := n) ha.ne
  simp only [Fintype.prod_prod_type, e]
  rw [Finset.prod_const, Finset.card_univ, ← norm_pow, ← Nat.cast_pow, hc, Nat.cast_mul]
  exact nmul (by simp) (natCast_mem (PadicComplexIntegers₂ p) c)

theorem exists_char (o : IsPol 𝐋 H) {Q : Submodule (𝓞 k) (Tor k n)} [Finite Q] (χ : AddChar Q ℂ) (q : Tor k n) :
    ∃ m : ℕ, m ≠ 0 ∧ ∃ f ∈ IntegralNormalisedThetaSet 𝐋 (m • H) X.ι, ∃ g ∈ IntegralNormalisedThetaSet 𝐋 (m • H) X.ι, IsUnitAtTorsionPoint f q ∧ IsUnitAtTorsionPoint g q ∧ ∀ t : Q, rat f g (q + t) = χ t := by
  have : DivisibleBy (Additive ℂˣ) ℕ := divisibleByOfSMulRightSurj _ _ fun {m} hm x =>
    let ⟨y, e⟩ := IsAlgClosed.exists_pow_nat_eq x.toMul.1 (Nat.pos_of_ne_zero hm)
    ⟨.ofMul (x.toMul.ofPow y hm e), Units.ext e⟩
  have := AddGroup.divisibleByIntOfDivisibleByNat (Additive ℂˣ)
  obtain ⟨η, hη⟩ := (Module.Baer.of_divisible (Additive ℂˣ)).extension_property_addMonoidHom
    (.mk' (fun t : Q => (𝐋).mkQ (pt X t.1)) fun s t => mk_eq.2 (((rep_pt X s.1).add (rep_pt X t.1)).iff.1 (rep_pt X _)))
    (fun s t h => Subtype.ext ((rep_pt X s.1).unique ((rep_pt X t.1).iff.2 (mk_eq.1 h))))
    (.mk' (fun t => .ofMul (χ.val_isUnit t).unit) fun s t => Units.ext (χ.map_add_eq_mul s t))
  have m0 := (Nat.card_pos (α := Q)).ne'
  obtain ⟨f, hf, g, hg, f1, g1, e⟩ := exists_eigen (hyp X n) o m0 ⟨fun z => (η ((𝐋).mkQ z)).toMul.1, by simp, by simp⟩
    (fun l hl => show (η ((𝐋).mkQ l)).toMul.1 = 1 by rw [mk_zero.2 hl]; simp) (rep_pt X q).tor
  rw [smul_smul] at hf hg
  refine ⟨_, by positivity, f, hf, g, hg, by simp [IsUnitAtTorsionPoint, f1], by simp [IsUnitAtTorsionPoint, g1], fun t => ?_⟩
  have z : Nat.card Q • t.1 = 0 := congrArg Subtype.val (card_nsmul_eq_zero' (x := t))
  rw [← ((rep_pt X q).add (rep_pt X t.1)).ratio (o.nsmul (by positivity)) hf.1 hg.1, e _ (rep_zero.1 (z ▸ (rep_pt X t.1).nsmul _))]
  exact congrArg (fun f : Q →+ Additive ℂˣ => (f t).toMul.1) hη

theorem trace_max (ha : IsMul X a) [Fintype (Ker X n a)] (o : IsPol 𝐋 H) (hf : f ∈ N 𝐋 H) (hg : g ∈ IntegralNormalisedThetaSet 𝐋 H X.ι) (u : IsUnitAtTorsionPoint g q)
    (χ : AddChar (Ker X n a) ℂ) : ∃ x ∈ two 𝐋, ‖X.ι ((∑ t, χ t * rat f g (q + t)) / Fintype.card (Ker X n a))‖ ≤ ‖X.ι (f x)‖ := by
  obtain ⟨x, hx, le⟩ := (hyp X n).exists_max o hf
  refine ⟨x, hx, ?_⟩
  by_cases h0 : f x = 0
  · have z (q) : f (pt X q) = 0 := by simpa [h0] using le _ (rep_pt X q).tor
    simp [rat, z]
  obtain ⟨m, hm, f', hf', g', hg', -, u', e⟩ := exists_char o χ q
  have := nmul (le_refl ‖X.ι (f x)‖) (trace ha ((o.nsmul hm).add o) (mul_mem_NI hf' ⟨Submodule.smul_mem _ (f x)⁻¹ hf, fun z hz => by
    simpa using inv_mul_le_one_of_le₀ (le z hz) (norm_nonneg _)⟩) (mul_mem_NI hg' hg) (q := q)
    (by rw [IsUnitAtTorsionPoint, Pi.mul_apply, map_mul, norm_mul, u, u', one_mul]))
  rw [← map_mul, ← mul_div_assoc, Finset.mul_sum] at this
  convert this using 5 with t
  simp only [← e, rat, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]; field_simp

end ArtinSoluble.Z.K.WittRigidity
