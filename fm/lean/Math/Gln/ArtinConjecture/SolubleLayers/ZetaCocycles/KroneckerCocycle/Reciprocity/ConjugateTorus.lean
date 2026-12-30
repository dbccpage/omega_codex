import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.ConjugateThetaValues
import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Reciprocity.Idele
noncomputable section
open Matrix NumberField Filter Topology Set
namespace ArtinSoluble.Z.K.Recip
variable {k : Type} [Field k] [NumberField k] {p : ℕ} [Fact p.Prime] (X X' : CMTypeData k p) (s : ℂ ≃+* ℂ)
local notation "ιk" => algebraMap k (Af k)

structure Link (J : Type) [Fintype J] where
  L : Submodule ℤ (J → ℂ)
  pol : ∃ H, IsPol L H
  e : J ≃ X.Φ
  e' : J ≃ X'.Φ
  ω : J → ℂ
  ω' : J → ℂ
  ne : ∀ j, ω j ≠ 0
  ne' : ∀ j, ω' j ≠ 0
  rat : ∀ l ∈ L, ∃ x, l = fun j => (e j).1 x * ω j
  rel : ∃ U ∈ 𝓝 (0 : Af k), ∀ x y, X'.b⁻¹.val * ιk y - X.b⁻¹.val * ιk x ∈ U →
    Rel s L (fun j => (e j).1 x * ω j) (vs s fun j => (e' j).1 y * ω' j)

theorem exists_generic {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} (h : IsLat L) : ∃ ω ∈ L, ∀ j, ω j ≠ 0 := by
  have : ∀ᶠ v : J → ℂ in 𝓝 1, ∀ j, v j ≠ 0 := eventually_all.2 fun j => (continuous_apply j).continuousAt.eventually_ne one_ne_zero
  obtain ⟨v, ⟨e, he⟩, hv⟩ := (Th.dense_pow h one_lt_two).inter_nhds_nonempty this
  exact ⟨_, he, by simpa using hv⟩

theorem exists_index {J : Type} [Fintype J] {L : Submodule ℤ (J → ℂ)} (h : IsLat L) (hJ : Fintype.card J * 2 ≤ Module.finrank ℚ k)
    (σ : J → k →+* ℂ) {ω : J → ℂ} (ne : ∀ j, ω j ≠ 0) (hω : ∀ a : 𝓞 k, (fun j => σ j a * ω j) ∈ L) (j : J) :
    ∃ m : ℕ, m ≠ 0 ∧ ∀ l ∈ L, ∃ a : 𝓞 k, (fun j => σ j a * ω j) = m • l := by
  have := h.discrete; have : IsZLattice ℝ L := ⟨h.span⟩
  let f : 𝓞 k →ₗ[ℤ] J → ℂ := (AddMonoidHom.mk' (fun (a : 𝓞 k) j => σ j a * ω j) fun a b => by ext; simp [add_mul]).toIntLinearMap
  refine exists_nsmul_le (L' := LinearMap.range f) h.fg fun l hl => ?_
  have e := (LinearMap.range (f.codRestrict L hω)).finrank_quotient_add_finrank
  rw [LinearMap.finrank_range_of_inj (f := f.codRestrict L hω) fun a b e =>
    RingOfIntegers.ext ((σ j).injective (mul_right_cancel₀ (ne j) (congrFun (congrArg Subtype.val e) j))),
    RingOfIntegers.rank, ZLattice.rank ℝ L, finrank_real_of_complex, Module.finrank_fintype_fun_eq_card] at e
  obtain ⟨m, m0, hm⟩ := (Module.finrank_eq_zero_iff (R := ℤ) (M := L ⧸ LinearMap.range (f.codRestrict L hω))).1 (by omega)
    (Submodule.Quotient.mk ⟨l, hl⟩)
  obtain ⟨a, ha⟩ := (Submodule.Quotient.mk_eq_zero (x := m.natAbs • (⟨l, hl⟩ : L)) _).1 (natAbs_nsmul_eq_zero.2 hm)
  exact ⟨m.natAbs, by simpa, a, congrArg Subtype.val ha⟩

theorem exists_link (h : ∀ σ, (s : ℂ →+* ℂ).comp σ ∈ X'.Φ ↔ σ ∈ X.Φ) :
    ∃ b, Nonempty (Link X { X' with b := b } s (Unit × X.Φ)) ∧ Nonempty (Link { X' with b := b } X s.symm (Unit × X.Φ)) := by
  obtain ⟨H, P⟩ := X.exists_pol (X.isLevel_std (n := Unit)).lat X.isLevel_std.tors
  have mem : ∀ l, l ∈ stdLat X.Φ Unit ↔ ∃ a : 𝓞 k, (fun j : Unit × X.Φ => j.2.1 a) = l := fun l =>
    ⟨fun ⟨a, e⟩ => ⟨a (), e⟩, fun ⟨a, e⟩ => ⟨fun _ => a, e⟩⟩
  have tor : ∀ l, l ∈ tors (stdLat X.Φ Unit) ↔ ∃ a : k, (fun j : Unit × X.Φ => j.2.1 a) = l := fun l => by
    rw [X.isLevel_std.tors]; exact ⟨fun ⟨a, e⟩ => ⟨a (), e⟩, fun ⟨a, e⟩ => ⟨fun _ => a, e⟩⟩
  generalize stdLat X.Φ Unit = L at *
  obtain ⟨j⟩ : Nonempty (Unit × X.Φ) := by
    obtain ⟨σ⟩ : Nonempty (k →+* ℂ) := inferInstance
    by_cases n : σ ∈ X.Φ
    exacts [⟨(), _, n⟩, ⟨(), _, (X.type σ).2 n⟩]
  have mul : ∀ (a : 𝓞 k) {z v}, Rel s L z (vs s v) → Rel s L (fun j => j.2.1 a * z j) (vs s fun j => s (j.2.1 a) * v j) := fun a z v r => by
    have := r.map (L' := L) P (LinearMap.mulLeft ℂ fun j : Unit × X.Φ => j.2.1 a) (by
      simp only [mem]; rintro _ ⟨b, rfl⟩; exact ⟨a * b, by ext; simp⟩)
    convert this using 1 <;> ext <;> simp
  obtain ⟨ω, hω, ne⟩ := exists_generic (isLat s P)
  have int : ∀ a : 𝓞 k, (fun j => s (j.2.1 a) * ω j) ∈ lat L s := fun a => mem_lat.2 (by simpa [← Pi.zero_def] using mul a (mem_lat.1 hω))
  obtain ⟨m, m0, hm⟩ := exists_index (isLat s P) (by simp [X.card_Φ]; omega) (fun j => (s : ℂ →+* ℂ).comp j.2.1) ne int j
  simp only [funext_iff, Pi.smul_apply, RingHom.comp_apply, RingHom.coe_coe] at hm
  have rat : ∀ l ∈ tors (lat L s), ∃ y, l = fun j => s (j.2.1 y) * ω j := fun l ⟨n, n0, hn⟩ => by
    obtain ⟨a, ha⟩ := hm _ hn
    exact ⟨(n : k)⁻¹ * ((m : k)⁻¹ * a), funext fun j => by simp [mul_assoc, ha, m0, n0]⟩
  obtain ⟨b, U, hU, r⟩ := exists_idele (fun x y => Rel s L (fun j => j.2.1 x) (vs s fun j => s (j.2.1 y) * ω j))
    (fun r r' => by convert r.sub r' using 1 <;> ext <;> simp [sub_mul])
    (fun a _ _ r => by simpa [mul_assoc] using mul a r)
    (fun a b => by simpa using (rel_of_mem ((mem _).2 ⟨a, rfl⟩)).add (mem_lat.1 (int b)))
    (fun x => by
      obtain ⟨v, r⟩ := exists_log s P fun j => j.2.1 x
      obtain ⟨y, rfl⟩ := rat v ((r.tors_iff P).1 ((tor _).2 ⟨x, rfl⟩))
      exact ⟨y, r⟩)
    ⟨m, by simpa, fun y r => (hm (fun j => s (j.2.1 y) * ω j) (mem_lat.2 (by simpa [← Pi.zero_def] using r))).imp fun a ha =>
      j.2.1.injective (s.injective (mul_right_cancel₀ (ne j) (by simp [ha, mul_assoc])))⟩
    (fun y => by
      obtain ⟨z, r⟩ := exists_rel s P (vs s fun j => s (j.2.1 y) * ω j)
      obtain ⟨n, n0, hn⟩ := (tor _).2 ⟨y, rfl⟩
      obtain ⟨a, ha⟩ := (mem _).1 hn
      obtain ⟨x, rfl⟩ := (tor z).1 ((r.tors_iff P).2 ⟨n, n0, by convert int a using 1; ext j; simp [congrFun ha j, mul_assoc]⟩)
      exact ⟨x, r⟩)
    (fun x r => ((mem fun j => j.2.1 x).1 (Rel.mem (s := s) (by simpa [← Pi.zero_def] using r) P)).imp fun a ha =>
      j.2.1.injective (congrFun ha j)) X.b
  let e := Equiv.punitProd X.Φ
  let e' : Unit × X.Φ ≃ X'.Φ := e.trans (Equiv.subtypeEquiv
    ⟨(s : ℂ →+* ℂ).comp, (s.symm : ℂ →+* ℂ).comp, fun _ => by ext; simp, fun _ => by ext; simp⟩ fun σ => (h σ).symm)
  obtain ⟨_, H', -, P', -⟩ := exists_conj s P
  refine ⟨b, ⟨⟨L, ⟨H, P⟩, e, e', 1, ω, by simp, ne, fun l hl => ?_, U, hU, fun x y hx => ?_⟩⟩,
    ⟨⟨lat L s, ⟨H', P'⟩, e', e, ω, 1, ne, by simp, fun l hl => rat l (mem_tors hl), -U, neg_mem_nhds_zero _ hU, fun y x hx => ?_⟩⟩⟩ <;>
    simp only [Pi.one_apply, mul_one]
  · exact ((mem l).1 hl).elim fun a ha => ⟨a, ha.symm⟩
  · exact r x y hx
  · exact (r x y (by simpa using hx)).symm P

variable {X X' s} {J n : Type} [Fintype J] [Fintype n] {L : Submodule ℤ (n × X.Φ → ℂ)}

theorem Link.exists_map (T : Link X X' s J) (hL : tors L = X.M n) : ∃ B : (n × X'.Φ → ℂ) →ₗ[ℂ] n × X.Φ → ℂ, Function.Injective B ∧
    ∀ y, ∀ V ∈ 𝓝 (X'.co y), ∃ x, X.co x ∈ V ∧ Rel s L (emb X.Φ x) (vs s (B (emb X'.Φ y))) := by
  classical
  refine ⟨.pi fun a => (T.ω' (T.e.symm a.2) / s (T.ω (T.e.symm a.2))) • .proj (a.1, T.e' (T.e.symm a.2)),
    fun v w e => funext fun a => by simpa [T.ne, T.ne'] using congrFun e (a.1, T.e (T.e'.symm a.2)), fun y V hV => ?_⟩
  obtain ⟨A, hA⟩ : ∃ A : n → (J → ℂ) →ₗ[ℂ] n × X.Φ → ℂ, ∀ i v a, A i v a = if a.1 = i then v (T.e.symm a.2) / T.ω (T.e.symm a.2) else 0 :=
    ⟨fun i => .pi fun a => if a.1 = i then (T.ω (T.e.symm a.2))⁻¹ • .proj (T.e.symm a.2) else 0, fun i v a => by
      split_ifs <;> simp [*, div_eq_inv_mul]⟩
  obtain ⟨U, hU, r⟩ := T.rel
  obtain ⟨H, P⟩ := T.pol
  have key : ∀ i, ∀ᶠ u in 𝓝 (X'.co y), ∀ x, u i = X.b⁻¹.val * ιk x →
      (A i fun j => (T.e j).1 x * T.ω j, A i (vs s fun j => (T.e' j).1 (y i) * T.ω' j)) ∈ Recip.rel s L := fun i => by
    obtain ⟨m, m0, hm⟩ := exists_nsmul_le (L' := L.comap ((A i).restrictScalars ℤ)) P.lat.fg fun l hl => by
      obtain ⟨m, m0, hm⟩ : A i l ∈ tors L := by
        obtain ⟨x, rfl⟩ := T.rat l hl
        exact hL ▸ ⟨Pi.single i x, funext fun a => by rw [hA]; split_ifs with h <;> simp [emb, h, T.ne]⟩
      exact ⟨m, m0, by rwa [← map_nsmul] at hm⟩
    have c : Continuous fun u : n → Af k => ιk (m : k)⁻¹ * (X'.co y i - u i) :=
      (continuous_const.sub (continuous_apply i)).const_mul _
    filter_upwards [c.tendsto' (X'.co y) 0 (by simp) hU] with u hu x hx
    have := (r ((m : k)⁻¹ * x) ((m : k)⁻¹ * y i) (by
      rw [map_mul, map_mul, mul_left_comm, mul_left_comm X.b⁻¹.val, ← mul_sub, ← hx]; exact hu)).map (L' := L) P
      (A i ∘ₗ (m • LinearMap.id)) hm
    change Rel s L (A i _) (A i _)
    rw [LinearMap.comp_apply, LinearMap.comp_apply] at this
    convert this using 2 <;> ext <;> simp [mul_assoc, m0]
  have d : DenseRange (X.co (n := n)) := DenseRange.piMap fun _ : n =>
    X.b⁻¹.mulLeft.surjective.denseRange.comp denseRange_algebraMap (continuous_const.mul continuous_id)
  obtain ⟨x, hx, h⟩ := d.mem_nhds (inter_mem hV (eventually_all.2 key))
  refine ⟨x, hx, ?_⟩
  have : Rel s L _ _ := (Recip.rel s L).sum_mem (t := .univ) fun i _ => h i (x i) rfl
  rw [Prod.fst_sum, Prod.snd_sum] at this
  convert this using 1 <;> ext <;> simp [hA, emb, T.ne]
  ring

theorem Link.conj (T : Link X X' s J) (hL : tors L = X.M n) {H} (h : IsPol L H) :
    ∃ (m : ℕ) (L' : _) (H' : _), m ≠ 0 ∧ tors L' = X'.M n ∧ IsPol L' H' ∧ ∀ θ ∈ theta L (m • H), ∃ θ' ∈ theta L' H',
      ∀ f, IsLocallyConstant f → (∀ x, f (X.co x) = normalisedValue (m • H) θ (emb X.Φ x)) → ∀ y, s (f (X'.co y)) = normalisedValue H' θ' (emb X'.Φ y) := by
  classical
  obtain ⟨B, inj, hB⟩ := T.exists_map hL
  obtain ⟨m, H', m0, P, key⟩ := exists_conj s h
  have tor : ∀ y, B (emb X'.Φ y) ∈ tors (lat L s) := fun y =>
    let ⟨x, _, r⟩ := hB y _ univ_mem; (r.tors_iff h).1 (hL ▸ ⟨x, rfl⟩)
  have S := X'.isLevel_std (n := n)
  have t : tors (stdLat X'.Φ n ⊓ (lat L s).comap (B.restrictScalars ℤ)) = X'.M n := by
    rw [tors_inf, S.tors, inter_eq_left]
    rintro _ ⟨y, rfl⟩
    obtain ⟨m, m0, hm⟩ := tor y
    exact ⟨m, m0, by rwa [← map_nsmul] at hm⟩
  obtain ⟨B, rfl⟩ := Matrix.toLin'.surjective B
  refine ⟨m, _, pullbackHermitianForm B H', m0, t, ⟨S.lat.of_nsmul one_ne_zero (fun a ha => by simpa using ha.1)
    (by rw [t, ← S.tors]; exact fun _ => mem_tors), posDef_pullbackHermitianForm inj P.pos, fun a ha b hb => ?_⟩, fun θ hθ => ?_⟩
  · rw [herm_pullbackHermitianForm]; exact P.even _ ha.2 _ hb.2
  obtain ⟨θ', hθ', key⟩ := key θ hθ
  refine ⟨_, comp_mem_theta hθ' B fun _ ha => ha.2, fun f hf e y => ?_⟩
  obtain ⟨N, N0, key⟩ := key _ (tor y)
  obtain ⟨y, rfl⟩ : ∃ y', N • y' = y := ⟨(N : k)⁻¹ • y, by ext; simp [N0]⟩
  obtain ⟨x, hx, r⟩ := hB y _ ((hf.comp_continuous (continuous_nsmul N)).eventually_eq _)
  rw [normalizedValue_comp_mulVec]
  refine .trans ?_ (key _ _ (by rw [map_nsmul, map_nsmul]) r).symm
  rw [← map_nsmul, ← e, map_nsmul, map_nsmul]
  exact congrArg s hx.symm

end ArtinSoluble.Z.K.Recip
