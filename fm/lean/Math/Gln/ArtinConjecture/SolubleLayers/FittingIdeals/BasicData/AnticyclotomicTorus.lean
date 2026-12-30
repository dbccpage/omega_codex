import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.LimitFields.Defs
noncomputable section
namespace ArtinSoluble
variable {p : ℕ} [Fact p.Prime] (K : Subgroup (𝔾 p)) (c : 𝔾 p) (S : Set (Place p))

structure IsAnticyclotomicChar {A : Type} [AddCommGroup A] [TopologicalSpace A] (a : K → A) : Prop where
  continuous : Continuous a
  map_mul : ∀ g h, a (g * h) = a g + a h
  unram : ∀ w ∉ S, ∀ g : K, (g : 𝔾 p) ∈ w.I → a g = 0
  conj : ∀ g h : K, (h : 𝔾 p) = c * g * c⁻¹ → a h = -a g

def torKer : Subgroup K :=
  ⨅ (a : K → ℤ_[p]) (h : IsAnticyclotomicChar K c S a),
    (MonoidHom.mk' (fun g => Multiplicative.ofAdd (a g)) h.map_mul).ker

variable {K c S} in
theorem mem_torKer {g : K} : g ∈ torKer K c S ↔ ∀ a : K → ℤ_[p], IsAnticyclotomicChar K c S a → a g = 0 := by
  simp only [torKer, Subgroup.mem_iInf]; rfl

instance : (torKer K c S).Normal :=
  Subgroup.normal_iInf_normal fun _ => Subgroup.normal_iInf_normal fun _ => inferInstance

instance isClosed_torKer : IsClosed (torKer K c S : Set K) := by
  simp only [torKer, Subgroup.coe_iInf]
  exact isClosed_iInter fun a => isClosed_iInter fun h => (isClosed_singleton (x := (0 : ℤ_[p]))).preimage h.continuous

theorem clKer_le_torKer : clKer K S ≤ torKer K c S := fun g hg => mem_torKer.2 fun a ha => by
  refine PadicInt.ext_of_toZModPow.1 fun n => ?_
  let f : K →* Multiplicative (ZMod (p ^ n)) :=
    MonoidHom.mk' (fun g => .ofAdd (PadicInt.toZModPow n (a g))) fun g h => by simp [ha.map_mul]
  rw [map_zero]
  refine Subgroup.mem_sInf.1 hg f.ker ⟨?_, Abelianization.commutator_subset_ker f, ⟨n, fun g => ?_⟩, ?_⟩
  · have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
    convert (IsUltrametricDist.isOpen_closedBall (0 : ℤ_[p]) (zpow_pos hp (-n : ℤ)).ne').preimage
      ha.continuous using 1
    ext g
    rw [Set.mem_preimage, mem_closedBall_zero_iff, PadicInt.norm_le_pow_iff_mem_span_pow,
      ← PadicInt.ker_toZModPow]
    rfl
  · rw [MonoidHom.mem_ker, map_pow]
    show p ^ n • PadicInt.toZModPow n (a g) = 0
    rw [nsmul_eq_mul, ZMod.natCast_self, zero_mul]
  · intro w hw g hg
    simp [f, ha.unram w hw g hg]

def Tor : Type := K ⧸ torKer K c S
instance : CommGroup (Tor K c S) :=
  { (inferInstanceAs (Group (K ⧸ torKer K c S)) : Group (Tor K c S)) with
    mul_comm := by
      rintro ⟨a⟩ ⟨b⟩
      refine QuotientGroup.eq.2 (clKer_le_torKer K c S (commutator_le_clKer K S ?_))
      have := Subgroup.commutator_mem_commutator (Subgroup.mem_top b⁻¹) (Subgroup.mem_top a⁻¹)
      simpa [commutatorElement_def, mul_assoc, commutator_def] using this }
instance : TopologicalSpace (Tor K c S) := inferInstanceAs (TopologicalSpace (K ⧸ torKer K c S))
instance : IsTopologicalGroup (Tor K c S) := inferInstanceAs (IsTopologicalGroup (K ⧸ torKer K c S))
instance : T2Space (Tor K c S) := inferInstanceAs (T2Space (K ⧸ torKer K c S))
instance (K : LimitField p) : CompactSpace (Tor (K : Subgroup (𝔾 p)) c S) :=
  inferInstanceAs (CompactSpace (_ ⧸ torKer (K : Subgroup (𝔾 p)) c S))

def toTor : K →ₜ* Tor K c S := ⟨QuotientGroup.mk' (torKer K c S), continuous_quot_mk⟩

def Tor.ofCl : Cl K S →ₜ* Tor K c S where
  toMonoidHom := QuotientGroup.map (clKer K S) (torKer K c S) (.id _) (clKer_le_torKer K c S)
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk

variable {S} {S' : Set (Place p)}

def Tor.map (h : S ⊆ S') : Tor K c S' →ₜ* Tor K c S where
  toMonoidHom := QuotientGroup.map (torKer K c S') (torKer K c S) (.id _) fun _ hg =>
    mem_torKer.2 fun a ha => mem_torKer.1 hg a { ha with unram := fun w hw => ha.unram w fun x => hw (h x) }
  continuous_toFun := continuous_quot_lift _ continuous_quot_mk

variable {K c}
@[simp] theorem Tor.ofCl_toCl (g : K) : Tor.ofCl K c S (toCl K S g) = toTor K c S g := rfl
@[simp] theorem Tor.map_toTor (h : S ⊆ S') (g : K) : Tor.map K c h (toTor K c S' g) = toTor K c S g := rfl
theorem toTor_surjective : Function.Surjective (toTor K c S) := Quot.mk_surjective
theorem Tor.ofCl_surjective : Function.Surjective (Tor.ofCl K c S) :=
  .of_comp (g := toCl K S) toTor_surjective
theorem Tor.map_surjective (h : S ⊆ S') : Function.Surjective (Tor.map K c h) :=
  .of_comp (g := toTor K c S') toTor_surjective

theorem toTor_eq_one {g : K} : toTor K c S g = 1 ↔ ∀ a : K → ℤ_[p], IsAnticyclotomicChar K c S a → a g = 0 :=
  (QuotientGroup.eq_one_iff g).trans mem_torKer

theorem toTor_conj {g h : K} (e : (h : 𝔾 p) = c * g * c⁻¹) : toTor K c S h = (toTor K c S g)⁻¹ := by
  rw [eq_inv_iff_mul_eq_one, ← map_mul, toTor_eq_one]
  intro a ha; rw [ha.map_mul, ha.conj g h e, neg_add_cancel]

theorem toTor_inertia {w : Place p} (hw : w ∉ S) {g : K} (hg : (g : 𝔾 p) ∈ w.I) : toTor K c S g = 1 :=
  toTor_eq_one.2 fun _ ha => ha.unram w hw g hg

instance : IsMulTorsionFree (Tor K c S) := by
  refine ⟨fun n hn x y (h : x ^ n = y ^ n) => ?_⟩
  rw [← div_eq_one] at h ⊢
  rw [← div_pow] at h
  obtain ⟨g, hg⟩ := toTor_surjective (x / y)
  rw [← hg, ← map_pow, toTor_eq_one] at h
  rw [← hg, toTor_eq_one]
  intro a ha
  have : a (g ^ n) = n • a g := map_pow (MonoidHom.mk' (fun g => Multiplicative.ofAdd (a g)) ha.map_mul) g n
  simpa [this, hn] using h a ha

end ArtinSoluble
