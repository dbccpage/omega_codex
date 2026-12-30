import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.GroupRingLinkage.Linkage

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArtinAllFieldsProofs.AugmentedRing
open IsLocalRing Ideal ArtinAllFields ArtinAllFields.CyclicPatchedModules

variable {A : Type} [CommRing A] {G : Type} [CommGroup G] [Fintype G]

noncomputable def nrm (χ : G →* A) : A := ∑ g, χ g

def aug (χ : G →* A) : Ideal A := span (Set.range fun g => χ g - 1)

def Triv (χ : G →* A) (J : Ideal A) : Prop := ∀ x, nrm χ * x ∈ J → x ∈ J ⊔ aug χ

variable {χ : G →* A} {J : Ideal A} {p : ℕ}

theorem nrm_mul_sub_one (χ : G →* A) (g : G) : nrm χ * (χ g - 1) = 0 := by
  rw [nrm, mul_sub, mul_one, sub_eq_zero, Finset.sum_mul]
  exact Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by simp [map_mul]

theorem nrm_mul_aug {x : A} (h : x ∈ aug χ) : nrm χ * x = 0 := by
  induction h using Submodule.span_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact nrm_mul_sub_one χ g
  | zero => simp
  | add x y _ _ a b => rw [mul_add, a, b, add_zero]
  | smul c x _ a => rw [smul_eq_mul, mul_left_comm, a, mul_zero]

theorem nrm_mul_mem {x : A} (h : x ∈ J ⊔ aug χ) : nrm χ * x ∈ J := by
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.1 h
  rw [mul_add, nrm_mul_aug hb, add_zero]; exact J.mul_mem_left _ ha

section groupRing
open MonoidAlgebra

abbrev IntegralGroupRing₃ (G : Type) := MonoidAlgebra ℤ G

noncomputable def ofHom (G : Type) [CommGroup G] : G →* IntegralGroupRing₃ G := MonoidAlgebra.of ℤ G

theorem gr_pow_mem (hp : p.Prime) (pg : IsPGroup p G) : ∃ M, aug (ofHom G) ^ M ≤ span {(p : IntegralGroupRing₃ G)} := by
  refine exists_pow_le_of_le_radical_of_fg (span_le.2 ?_) ?_
  · rintro _ ⟨g, rfl⟩
    obtain ⟨k, hk⟩ := pg g
    refine ⟨p ^ k, ?_⟩
    obtain ⟨r, hr⟩ := exists_add_pow_prime_pow_eq hp (ofHom G g - 1) 1 k
    rw [sub_add_cancel, ← map_pow, hk, map_one, one_pow, mul_one, add_assoc, add_comm (1 : IntegralGroupRing₃ G), ← add_assoc] at hr
    refine mem_span_singleton'.2 ⟨-((ofHom G g - 1) * r), ?_⟩
    linear_combination hr
  · exact Submodule.fg_span (Set.finite_range _)

theorem gr_mem_iff {x : IntegralGroupRing₃ G} : x ∈ span {(p : IntegralGroupRing₃ G)} ↔ ∀ g, (p : ℤ) ∣ x.coeff g := by
  rw [mem_span_singleton]
  constructor
  · rintro ⟨y, rfl⟩ g
    exact ⟨y.coeff g, by simp [MonoidAlgebra.natCast_def]⟩
  · intro h
    choose c hc using h
    refine ⟨∑ g, MonoidAlgebra.single g (c g), MonoidAlgebra.ext (Finsupp.ext fun g => ?_)⟩
    classical
    rw [hc g]
    simp [MonoidAlgebra.natCast_def, Finsupp.single_apply]

theorem gr_fixed {x : IntegralGroupRing₃ G} (h : ∀ g, (ofHom G g - 1) * x ∈ span {(p : IntegralGroupRing₃ G)}) :
    x - (x.coeff 1 : IntegralGroupRing₃ G) * nrm (ofHom G) ∈ span {(p : IntegralGroupRing₃ G)} := by
  classical
  refine gr_mem_iff.2 fun g => ?_
  have := gr_mem_iff.1 (h g⁻¹) 1
  rw [← zsmul_eq_mul, nrm, Finset.smul_sum]
  simpa [ofHom, sub_mul, MonoidAlgebra.single_mul_apply, Finsupp.single_apply] using this

end groupRing

noncomputable def grHom (χ : G →* A) : IntegralGroupRing₃ G →+* A := (MonoidAlgebra.lift ℤ A G χ).toRingHom

@[simp] theorem grHom_ofHom (χ : G →* A) (g : G) : grHom χ (ofHom G g) = χ g := by simp [grHom, ofHom]

@[simp] theorem grHom_nrm (χ : G →* A) : grHom χ (nrm (ofHom G)) = nrm χ := by simp [nrm]

theorem map_aug (χ : G →* A) : (aug (ofHom G)).map (grHom χ) = aug χ := by
  rw [aug, aug, map_span, ← Set.range_comp]
  congr 2
  funext g; simp

theorem aug_pow_le (hp : p.Prime) (pg : IsPGroup p G) (hJ : (p : A) ∈ J) : ∃ M, aug χ ^ M ≤ J := by
  obtain ⟨M, hM⟩ := gr_pow_mem (G := G) hp pg
  refine ⟨M, ?_⟩
  rw [← map_aug, ← Ideal.map_pow]
  refine (Ideal.map_mono hM).trans ?_
  simpa [Ideal.map_span, span_singleton_le_iff_mem] using hJ

theorem intCast_mem_of_dvd (hJ : (p : A) ∈ J) {n : ℤ} (h : (p : ℤ) ∣ n) : (n : A) ∈ J := by
  obtain ⟨m, rfl⟩ := h
  simpa using J.mul_mem_right (m : A) hJ

theorem exists_indep (K M : Type) [DivisionRing K] [AddCommGroup M] [Module K M] :
    ∃ (X : Type) (B : X → M), LinearIndependent K B ∧ ∀ x, ∃ c : X →₀ K, x = c.sum fun b z => z • B b :=
  let B := Module.Basis.ofVectorSpace K M
  ⟨_, B, B.linearIndependent, fun x => ⟨B.repr x, by rw [← Finsupp.linearCombination_apply, B.linearCombination_repr]⟩⟩

theorem exists_basis (hp : p.Prime) (pg : IsPGroup p G) (hJ : (p : A) ∈ J) (H : Triv χ J) :
    ∃ (X : Type) (e : X → A),
      (∀ x, ∃ f : X →₀ IntegralGroupRing₃ G, x - (f.sum fun b r => grHom χ r * e b) ∈ J) ∧
      ∀ f : X →₀ IntegralGroupRing₃ G, (f.sum fun b r => grHom χ r * e b) ∈ J → ∀ b, f b ∈ span {(p : IntegralGroupRing₃ G)} := by
  classical
  haveI := Fact.mk hp
  letI : Module (ZMod p) (A ⧸ (J ⊔ aug χ)) := AddCommGroup.zmodModule fun x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rw [← map_nsmul, Ideal.Quotient.eq_zero_iff_mem, nsmul_eq_mul]
    exact mem_sup_left (J.mul_mem_right _ hJ)
  obtain ⟨X, B, hli, hspan⟩ := exists_indep (ZMod p) (A ⧸ (J ⊔ aug χ))
  choose e he using fun b => Ideal.Quotient.mk_surjective (B b)
  refine ⟨_, e, ?_, ?_⟩
  · let ev : (X →₀ IntegralGroupRing₃ G) →+ A :=
      Finsupp.liftAddHom fun b => (AddMonoidHom.mulRight (e b)).comp (grHom χ).toAddMonoidHom
    have hev : ∀ f, ev f = f.sum fun b r => grHom χ r * e b := fun f => rfl
    have hsc : ∀ (r : IntegralGroupRing₃ G) f, ev (r • f) = grHom χ r * ev f := fun r f => by
      rw [hev, hev, Finsupp.sum_smul_index (by simp), Finsupp.mul_sum]
      simp [mul_assoc]
    have base : ∀ x, ∃ f, x - ev f ∈ J ⊔ aug χ := fun x => by
      obtain ⟨c, hc⟩ := hspan (Ideal.Quotient.mk _ x)
      refine ⟨c.mapRange (fun z => ((z.cast : ℤ) : IntegralGroupRing₃ G)) (by simp), Ideal.Quotient.eq.1 ?_⟩
      rw [hev, Finsupp.sum_mapRange_index (by simp), map_finsuppSum]
      rw [hc]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only
      rw [map_intCast, ← zsmul_eq_mul, map_zsmul, he, ← Int.cast_smul_eq_zsmul (ZMod p), ZMod.intCast_zmod_cast]
    obtain ⟨M, hM⟩ := aug_pow_le (χ := χ) hp pg hJ
    suffices key : ∀ n x, ∃ f, x - ev f ∈ J ⊔ aug χ ^ n from fun x => by
      obtain ⟨f, hf⟩ := key M x
      exact ⟨f, sup_le le_rfl hM hf⟩
    intro n
    induction n with
    | zero => exact fun x => ⟨0, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨f, hf⟩ := ih x
      obtain ⟨j, hj, k, hk, e⟩ := Submodule.mem_sup.1 hf
      suffices h : ∀ k ∈ aug χ ^ n, ∃ f, k - ev f ∈ J ⊔ aug χ ^ (n + 1) by
        obtain ⟨f', hf'⟩ := h k hk
        refine ⟨f + f', ?_⟩
        convert add_mem (mem_sup_left (T := aug χ ^ (n + 1)) hj) hf' using 1
        rw [map_add]; linear_combination -e
      clear hk k e
      intro k hk
      rw [← map_aug, ← Ideal.map_pow] at hk
      induction hk using Submodule.span_induction with
      | mem k hk =>
        obtain ⟨r, hr, rfl⟩ := hk
        obtain ⟨f, hf⟩ := base 1
        refine ⟨r • f, ?_⟩
        rw [hsc, show grHom χ r - grHom χ r * ev f = grHom χ r * (1 - ev f) by ring]
        obtain ⟨j, hj, i, hi, e⟩ := Submodule.mem_sup.1 hf
        rw [← e, mul_add, pow_succ]
        refine add_mem (mem_sup_left (J.mul_mem_left _ hj)) (mem_sup_right (mul_mem_mul ?_ hi))
        rw [← map_aug, ← Ideal.map_pow]; exact mem_map_of_mem _ hr
      | zero => exact ⟨0, by simp⟩
      | add a b _ _ ha hb =>
        obtain ⟨f, hf⟩ := ha
        obtain ⟨f', hf'⟩ := hb
        exact ⟨f + f', by convert add_mem hf hf' using 1; rw [map_add]; ring⟩
      | smul c a ha' ih' =>
        obtain ⟨fa, hfa⟩ := ih'
        obtain ⟨fc, hfc⟩ := base c
        have ha : a ∈ aug χ ^ n := by rw [← map_aug, ← Ideal.map_pow]; exact ha'
        obtain ⟨j, hj, i, hi, e⟩ := Submodule.mem_sup.1 hfc
        have main : ∀ (f : X →₀ IntegralGroupRing₃ G), ∃ f', ev f * a - ev f' ∈ J ⊔ aug χ ^ (n + 1) := by
          intro f
          have one : ∀ (r : IntegralGroupRing₃ G), r ∈ aug (ofHom G) ^ n → ∀ z, ∃ f', z * grHom χ r - ev f' ∈ J ⊔ aug χ ^ (n + 1) := by
            intro r hr z
            obtain ⟨fz, hfz⟩ := base z
            refine ⟨r • fz, ?_⟩
            rw [hsc, show z * grHom χ r - grHom χ r * ev fz = grHom χ r * (z - ev fz) by ring]
            obtain ⟨j, hj, i, hi, e⟩ := Submodule.mem_sup.1 hfz
            rw [← e, mul_add, pow_succ]
            refine add_mem (mem_sup_left (J.mul_mem_left _ hj)) (mem_sup_right (mul_mem_mul ?_ hi))
            rw [← map_aug, ← Ideal.map_pow]; exact mem_map_of_mem _ hr
          revert f
          suffices h : ∀ z, ∃ f', z * a - ev f' ∈ J ⊔ aug χ ^ (n + 1) from fun f => h _
          clear hfa fa ih
          clear ha
          induction ha' using Submodule.span_induction with
          | mem a ha => obtain ⟨r, hr, rfl⟩ := ha; exact one r hr
          | zero => exact fun z => ⟨0, by simp⟩
          | add a b _ _ ha hb =>
            intro z
            obtain ⟨f, hf⟩ := ha z
            obtain ⟨f', hf'⟩ := hb z
            exact ⟨f + f', by convert add_mem hf hf' using 1; rw [map_add]; ring⟩
          | smul c a _ ha => exact fun z => by simpa [mul_assoc] using ha (z * c)
        obtain ⟨f', hf'⟩ := main fc
        refine ⟨f', ?_⟩
        rw [smul_eq_mul, show c * a - ev f' = (ev fc * a - ev f') + j * a + a * i by linear_combination -a * e, pow_succ]
        exact add_mem (add_mem (pow_succ (aug χ) n ▸ hf') (mem_sup_left (J.mul_mem_right _ hj))) (mem_sup_right (mul_mem_mul ha hi))
  · obtain ⟨M, hM⟩ := gr_pow_mem (G := G) hp pg
    suffices key : ∀ n (f : _ →₀ IntegralGroupRing₃ G), (∀ r ∈ aug (ofHom G) ^ n, ∀ b, r * f b ∈ span {(p : IntegralGroupRing₃ G)}) →
        (f.sum fun b r => grHom χ r * e b) ∈ J → ∀ b, f b ∈ span {(p : IntegralGroupRing₃ G)} from
      fun f hf => key M f (fun r hr b => mul_mem_right _ _ (hM hr)) hf
    intro n
    induction n with
    | zero => exact fun f h _ b => by simpa using h 1 (by simp) b
    | succ n ih =>
      intro f h hf
      have fx : ∀ g b, (ofHom G g - 1) * f b ∈ span {(p : IntegralGroupRing₃ G)} := fun g b => by
        simpa using ih ((ofHom G g - 1) • f) (fun r hr b => by
          simpa [mul_assoc] using h (r * (ofHom G g - 1)) (pow_succ (aug (ofHom G)) n ▸ mul_mem_mul hr (subset_span ⟨g, rfl⟩)) b) (by
          rw [Finsupp.sum_smul_index (by simp)]
          simpa [Finsupp.mul_sum, mul_assoc] using J.mul_mem_left (χ g - 1) hf) b
      have main : (f.sum fun b r => ((r.coeff 1 : ℤ) : A) * e b) ∈ J ⊔ aug χ := by
        refine H _ ?_
        rw [Finsupp.mul_sum]
        have : (f.sum fun b r => nrm χ * ((r.coeff 1 : A) * e b)) =
            (f.sum fun b r => grHom χ r * e b) - f.sum fun b r => (grHom χ (r - (r.coeff 1 : IntegralGroupRing₃ G) * nrm (ofHom G))) * e b := by
          rw [← Finsupp.sum_sub]
          exact Finset.sum_congr rfl fun b _ => by simp; ring
        rw [this]
        refine sub_mem hf (J.sum_mem fun b _ => J.mul_mem_right _ ?_)
        obtain ⟨z, hz⟩ := mem_span_singleton'.1 (gr_fixed fun g => fx g b)
        rw [← hz]; simpa using J.mul_mem_left _ hJ
      have zero : (f.sum fun b r => ((r.coeff 1 : ℤ) : ZMod p) • B b) = 0 := by
        rw [← Ideal.Quotient.eq_zero_iff_mem.2 main, map_finsuppSum]
        refine Finset.sum_congr rfl fun b _ => ?_
        dsimp only
        rw [Int.cast_smul_eq_zsmul, ← he, ← map_zsmul, zsmul_eq_mul]
      intro b
      have c0 : ((((f b).coeff 1 : ℤ)) : ZMod p) = 0 := by
        by_cases hb : b ∈ f.support
        · exact linearIndependent_iff'.1 hli f.support (fun b => (((f b).coeff 1 : ℤ) : ZMod p)) zero b hb
        · simp [Finsupp.notMem_support_iff.1 hb]
      have := gr_fixed fun g => fx g b
      obtain ⟨z, hz⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).1 c0
      rw [hz] at this
      have h2 : (((p : ℤ) * z : ℤ) : IntegralGroupRing₃ G) * nrm (ofHom G) ∈ span {(p : IntegralGroupRing₃ G)} := mem_span_singleton'.2 ⟨z * nrm (ofHom G), by push_cast; ring⟩
      simpa using add_mem this h2

theorem mem_of_fixed (hp : p.Prime) (pg : IsPGroup p G) (hJ : (p : A) ∈ J) (H : Triv χ J) {x : A}
    (h : ∀ g, (χ g - 1) * x ∈ J) : x ∈ J ⊔ span {nrm χ} := by
  obtain ⟨X, e, su, inj⟩ := exists_basis hp pg hJ H
  obtain ⟨f, hf⟩ := su x
  have fx : ∀ g b, (ofHom G g - 1) * f b ∈ span {(p : IntegralGroupRing₃ G)} := fun g b => by
    simpa using inj ((ofHom G g - 1) • f) (by
      rw [Finsupp.sum_smul_index (by simp)]
      simpa [Finsupp.mul_sum, mul_assoc, mul_sub] using sub_mem (h g) (J.mul_mem_left (χ g - 1) hf)) b
  refine mem_sup.2 ⟨f.sum fun b r => (r.coeff 1 : A) * e b, ?_⟩
  rw [show x - (f.sum fun b r => (r.coeff 1 : A) * e b) * nrm χ = (x - f.sum fun b r => grHom χ r * e b) +
      f.sum fun b r => grHom χ (r - (r.coeff 1 : IntegralGroupRing₃ G) * nrm (ofHom G)) * e b by
    rw [Finsupp.sum_mul, sub_add, ← Finsupp.sum_sub]
    congr 1
    exact Finset.sum_congr rfl fun b _ => by simp; ring]
  refine add_mem hf (J.sum_mem fun b _ => J.mul_mem_right _ ?_)
  obtain ⟨z, hz⟩ := mem_span_singleton'.1 (gr_fixed fun g => fx g b)
  rw [← hz]; simpa using J.mul_mem_left _ hJ

variable {x y : A}

theorem Triv.sup (hp : p.Prime) (pg : IsPGroup p G) (hJ : (p : A) ∈ J) (H : Triv χ J) (r : Reg J x) :
    Triv χ (J ⊔ span {x}) := fun z hz => by
  obtain ⟨w, hw⟩ := mem_sup.1 hz
  have fix' : ∀ g, (χ g - 1) * w ∈ J := fun g => r _ (by
    have := J.mul_mem_left (χ g - 1) hw
    have e := nrm_mul_sub_one χ g
    convert neg_mem this using 1
    linear_combination z * e)
  obtain ⟨v, hv⟩ := mem_sup.1 (mem_of_fixed hp pg hJ H fix')
  obtain ⟨a, ha, b, hb, e⟩ := Submodule.mem_sup.1 (H (z - x * v) (by convert add_mem hw (J.mul_mem_left x hv) using 1; ring))
  rw [show z = a + b + v * x by linear_combination -e]
  exact add_mem (add_mem (mem_sup_left (mem_sup_left ha)) (mem_sup_right hb))
    (mem_sup_left (mem_sup_right (mul_mem_left _ _ (mem_span_singleton_self x))))

theorem Triv.reg (H : Triv χ J) (r : Reg J x) : Reg (J ⊔ aug χ) x := fun z hz =>
  H z (r _ (by rw [mul_left_comm]; exact nrm_mul_mem hz))

theorem Triv.ann_aug (hp : p.Prime) (pg : IsPGroup p G) (hJ : (p : A) ∈ J) (h1 : Ann J x y) (h2 : Ann J y x)
    (H : Triv χ J) (Hx : Triv χ (J ⊔ span {x})) : Ann (J ⊔ aug χ) x y := by
  refine ann_mk (mem_sup_left (mul_mem_of_ann h1)) fun z hz => ?_
  obtain ⟨w, hw⟩ := mem_sup.1 ((h1 _).1 (show x * (nrm χ * z) ∈ J by rw [mul_left_comm]; exact nrm_mul_mem hz))
  have fix' : ∀ g, (χ g - 1) * w ∈ J ⊔ span {x} := fun g => (h2 _).1 (by
    convert neg_mem (J.mul_mem_left (χ g - 1) hw) using 1
    linear_combination z * nrm_mul_sub_one χ g)
  obtain ⟨v, hv⟩ := mem_sup.1 (mem_of_fixed hp pg (mem_sup_left hJ) Hx fix')
  obtain ⟨c, hc⟩ := mem_sup.1 hv
  have key : nrm χ * (z - y * v) ∈ J := by
    convert add_mem (add_mem hw (J.mul_mem_left y hc)) (J.mul_mem_left c (mul_mem_of_ann h1)) using 1; ring
  exact mem_sup.2 ⟨v, by rw [mul_comm]; exact H _ key⟩

theorem Triv.of_ann (h1 : Ann J x y) (H : Triv χ J) (h : Ann (J ⊔ aug χ) x y) : Triv χ (J ⊔ span {y}) := fun z hz => by
  have := H (x * z) (by rw [mul_left_comm]; exact (h1 _).2 hz)
  rw [sup_right_comm]
  exact (h z).1 this

section local_
variable [IsLocalRing A] [IsNoetherianRing A]

end local_

end ArtinAllFieldsProofs.AugmentedRing
